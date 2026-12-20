import Procedure
import Session

/-!
# From state files to a national count
The roster, seat identities, operative judicial determinations, state-law facts
and votes of each House are inputs. A failed check requests review. It never
converts uncertain evidence into a failure to appoint.
-/
namespace ECRA

structure Vacancy where
  priorLaw : Bool
  vacantAtMeeting : Bool
  lawfullyFilled : Bool
  deriving Repr

/-- Missing means an established failure to appoint. Unknown records use
'unresolved'. A vacancy carries the ID of the original elector's certificate. -/
inductive Slot where
  | missing
  | unresolved
  | certified (id : Nat) (r : Return)
  | replacement (id : Nat) (v : Vacancy) (r : Return)
  deriving Repr

def filingsOf (s : Slot) : List Filing :=
  match s with
  | .certified _ r | .replacement _ _ r =>
    r.certifications ++ r.president.challenges ++ r.vicePresident.challenges
  | _ => []

def onTarget (r : Return) : Bool :=
  r.certifications.all (fun f => decide (f.matter ≠ .regularity)) &&
    (r.president.challenges ++ r.vicePresident.challenges).all
      (fun f => decide (f.matter ≠ .certification))

/-- § 15(e)(1)(A) mentions lawful replacements explicitly. Subparagraph (B)
names electors appointed under § 5. A contested § 4-only replacement with a
sustained challenge goes to review instead of extending (B) by assumption. -/
def resolve (m : Members) (selected : Option Nat) : Slot → Option Seat
  | .missing => some .missing
  | .unresolved => none
  | .certified id r =>
    if selected = some id ∧ onTarget r then some (certifiedSeat m r) else none
  | .replacement id v r =>
    if selected = some id ∧ onTarget r ∧
       vacancyAuthorized v.priorLaw v.vacantAtMeeting v.lawfullyFilled ∧
       blocked m .certification r.certifications = false ∧
       blocked m .regularity r.president.challenges = false ∧
       blocked m .regularity r.vicePresident.challenges = false then
      some (.appointed r.president.choice r.vicePresident.choice)
    else none

theorem wrong_certificate_review (m : Members) (selected : Option Nat) (id : Nat)
    (r : Return) (h : selected ≠ some id) : resolve m selected (.certified id r) = none := by
  simp [resolve, h]

theorem lawful_replacement (m : Members) (id : Nat) (p v : Candidate) :
    resolve m (some id) (.replacement id ⟨true, true, true⟩
      ⟨⟨some p, []⟩, ⟨some v, []⟩, []⟩) = some (.appointed (some p) (some v)) := by
  simp [resolve, onTarget, vacancyAuthorized, blocked]

structure StateFile where
  name : String
  entitlement : Nat
  authority : Executive
  certificates : List Certificate
  orders : List Relief
  federalRulingsRespected : Bool
  slots : List Slot
  deriving Repr

def batchOf (f : StateFile) : Batch := ⟨f.name, f.slots.flatMap filingsOf⟩

def resolveAll (m : Members) (sel : Option Nat) (ss : List Slot) : Option (List Seat) :=
  ss.mapM (resolve m sel)

theorem resolve_length (m : Members) (sel : Option Nat) (ss : List Slot) (xs : List Seat)
    (h : resolveAll m sel ss = some xs) : xs.length = ss.length := by
  unfold resolveAll at *
  induction ss generalizing xs with
  | nil => simp at h; simp [← h]
  | cons s ss ih =>
    cases hd : resolve m sel s <;> cases ht : ss.mapM (resolve m sel) <;>
      simp [List.mapM_cons, hd, ht] at h
    rw [← h]
    simp [ih _ ht]

theorem unknown_halts (m : Members) (sel : Option Nat) (a b : List Slot) :
    resolveAll m sel (a ++ .unresolved :: b) = none := by
  unfold resolveAll
  induction a with
  | nil => simp [List.mapM_cons, resolve]
  | cons s ss ih =>
    cases h : resolve m sel s <;> simp [List.mapM_cons, ih, h]

def stateSeats (m : Members) (f : StateFile) : Option (List Seat) :=
  if f.federalRulingsRespected && decide (f.slots.length = f.entitlement) then
    resolveAll m (controllingCertificate f.authority f.certificates f.orders) f.slots
  else none

theorem exact_entitlement (m : Members) (f : StateFile) (ss : List Seat)
    (h : stateSeats m f = some ss) :
    base ss + ss.count .missing + ss.count .removed = f.entitlement := by
  unfold stateSeats at h
  split at h
  next checks =>
    rw [adjusted_base, resolve_length _ _ _ _ h]
    simp at checks
    exact checks.2
  next => contradiction

theorem federal_rulings_binding (m : Members) (f : StateFile)
    (h : f.federalRulingsRespected = false) : stateSeats m f = none := by
  simp [stateSeats, h]

def runSession (m : Members) : Session → List Action → Option Session
  | s, [] => some s
  | s, a :: as => (step m s a).bind (fun t => runSession m t as)

theorem veto_stops_trace (m : Members) (s : Session) (before after : List Action) :
    runSession m s (before ++ .chairRuling :: after) = none := by
  induction before generalizing s with
  | nil => simp [runSession, chair_cannot_rule]
  | cons a as ih =>
    cases h : step m s a <;> simp [runSession, h, ih]

structure Outcome where
  appointed : Nat
  needed : Nat
  president : Option Candidate
  vicePresident : Option Candidate
  deriving Repr, DecidableEq

def result (ss : List Seat) : Outcome :=
  ⟨base ss, majority (base ss), winner .president ss, winner .vicePresident ss⟩

/-- Validate a completed trace against the case files. The external roster
supplies the election's jurisdictions and lawful entitlements. -/
def auditCount (m : Members) (opening : Opening) (roster : List (String × Nat))
    (fs : List StateFile) (trace : List Action) : Option Outcome := do
  guard (fs.map (fun f => (f.name, f.entitlement)) == roster)
  let initial ← beginSession opening (fs.map batchOf)
  let final ← runSession m initial trace
  guard (final.phase == .closed)
  let states ← fs.mapM (stateSeats m)
  return result states.flatten

theorem no_unilateral_result (m : Members) (op : Opening) (roster : List (String × Nat))
    (fs : List StateFile) (xs ys : List Action) :
    auditCount m op roster fs (xs ++ .chairRuling :: ys) = none := by
  unfold auditCount
  cases h : beginSession op (fs.map batchOf) <;>
    simp [veto_stops_trace] <;> split <;> rfl

/-- A fictitious fully staffed Congress and a filing at the two minima. -/
def full : Members := ⟨100, 435⟩

def both (g : Ground) : Filing :=
  ⟨allegation g, true, ⟨20,87⟩, true, true, true, true⟩

def disputed (g : Ground) : Seat :=
  let p : Ballot := ⟨some 2, if g = .regularity then [both g] else []⟩
  let v : Ballot := ⟨some 4, []⟩
  certifiedSeat full ⟨p, v, if g = .certification then [both g] else []⟩

theorem two_grounds :
    disputed .certification = .removed ∧ disputed .regularity = .appointed none (some 4) := by
  decide

def comparison (a b : Nat) (g : Ground) : List Seat :=
  disputed g :: (List.replicate a (.appointed (some 1) (some 3)) ++
    List.replicate b (.appointed (some 2) (some 4)))

theorem comparison_president (a b : Nat) (g : Ground) :
    tally .president (comparison a b g) 1 = a ∧ tally .president (comparison a b g) 2 = b := by
  cases g <;>
    simp [comparison, two_grounds.1, two_grounds.2, tally, choices, ballotFor,
      List.filterMap_cons, List.filterMap_replicate, List.count_replicate]

theorem comparison_base (a b : Nat) :
    base (comparison a b .certification) = a + b ∧
    base (comparison a b .regularity) = 1 + (a + b) := by
  simp [comparison, two_grounds.1, two_grounds.2, base, base_append, base_replicate, weight]

theorem comparison_third (a b : Nat) (g : Ground) (c : Candidate)
    (h₁ : c ≠ 1) (h₂ : c ≠ 2) : tally .president (comparison a b g) c = 0 := by
  cases g <;>
    simp [comparison, two_grounds.1, two_grounds.2, tally, choices, ballotFor,
      List.filterMap_cons, List.filterMap_replicate, List.count_replicate, Ne.symm h₁, Ne.symm h₂]

theorem pivotal_269 :
    winner .president (comparison 269 268 .certification) = some 1 ∧
    winner .president (comparison 269 268 .regularity) = none := by
  constructor
  · rw [winner_iff, (comparison_base 269 268).1, (comparison_president 269 268 .certification).1]
    decide
  · rw [no_winner_iff]
    intro c
    rw [(comparison_base 269 268).2]
    by_cases h₁ : c = 1
    · rw [h₁, (comparison_president 269 268 .regularity).1]
      decide
    by_cases h₂ : c = 2
    · rw [h₂, (comparison_president 269 268 .regularity).2]
      decide
    rw [comparison_third _ _ _ _ h₁ h₂]
    decide

end ECRA
