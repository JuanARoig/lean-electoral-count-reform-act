import Count

/-!
# Joint session
3 U.S.C. §§ 15–18. A state has one debate budget per chamber across all
questions. Actions represent the completion of the indicated duties.
-/
namespace ECRA

structure Opening where
  januaryDay : Nat
  minuteAfterMidnight : Nat
  houseHall : Bool
  presidentOfSenatePresiding : Bool
  senateTellers : Nat
  houseTellers : Nat
  dulyAppointed : Bool
  deriving Repr

def opensCorrectly (s : Opening) : Bool :=
  decide (s.januaryDay = 6 ∧ s.minuteAfterMidnight = 780 ∧
          s.senateTellers = 2 ∧ s.houseTellers = 2) &&
    s.houseHall && s.presidentOfSenatePresiding && s.dulyAppointed

structure Speech where
  memberId : Nat
  majorityTime : Bool
  seconds : Nat
  deriving Repr, DecidableEq

def spent (side : Bool) : List Speech → Nat
  | [] => 0
  | s :: ss => (if s.majorityTime = side then s.seconds else 0) + spent side ss

def duration : List Speech → Nat
  | [] => 0
  | s :: ss => s.seconds + duration ss

/-- Each side controls 60 minutes and may leave time unused. -/
def debate (ss : List Speech) : Bool :=
  decide ((ss.map Speech.memberId).Nodup ∧ spent true ss ≤ 3600 ∧ spent false ss ≤ 3600) &&
    ss.all (fun s => decide (s.seconds ≤ 300))

theorem time_partition (ss : List Speech) :
    duration ss = spent true ss + spent false ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases h : s.majorityTime <;> simp [duration, spent, h] <;> omega

theorem debate_limits (ss : List Speech) (ok : debate ss = true) :
    duration ss ≤ 7200 ∧ (ss.map Speech.memberId).Nodup ∧ ∀ s ∈ ss, s.seconds ≤ 300 := by
  simp [debate, List.all_eq_true] at ok
  refine ⟨?_, ok.1.1, ok.2⟩
  rw [time_partition]
  omega

theorem cannot_speak_twice (s t : Speech) (ss : List Speech) (h : s.memberId = t.memberId) :
    debate (s :: t :: ss) = false := by
  simp [debate, h]

/-- At a recess request, day 0 is the opening day. Resume time is an absolute
minute offset from today's midnight, with Sunday skipped for the outer limit. -/
def recess (day : Nat) (question separateDirection tomorrowSunday : Bool)
    (now resumeAt : Nat) : Bool :=
  question && separateDirection &&
    decide (day < 5 ∧ now < 1440 ∧ now < resumeAt ∧
      resumeAt ≤ (if tomorrowSunday then 2 else 1) * 1440 + 600)

theorem fifth_day_bar {day : Nat} (h : 5 ≤ day) (q d sun : Bool) (now stop : Nat) :
    recess day q d sun now stop = false := by
  simp [recess, Nat.not_lt.mpr h]

inductive Phase where
  | ready | opened | read | called | separate | voted | reconvened | declared | closed
  deriving Repr, DecidableEq

/-- A ready state still has to open the head of the alphabetized docket.
All papers for that jurisdiction are represented by one batch. -/
structure Batch where
  jurisdiction : String
  filings : List Filing
  deriving Repr, DecidableEq

structure Session where
  docket : List Batch
  phase : Phase
  deriving Repr, DecidableEq

inductive Action where
  | openNext (name : String)
  | handToTellersAndRead
  | callForObjections
  | clearIfNone
  | withdraw
  | voteOnEveryMatter (senate house : List Speech)
  | meetAgain
  | announceDecisions
  | declareAndRecord
  | dissolve
  | chairRuling
  | jointDebate
  deriving Repr

def beginSession (s : Opening) (bs : List Batch) : Option Session :=
  if opensCorrectly s && decide ((bs.map Batch.jurisdiction).Nodup) then
    some ⟨bs.mergeSort (fun a b => decide (a.jurisdiction ≤ b.jurisdiction)), .ready⟩
  else none

theorem alphabetical_docket (s : Opening) (bs : List Batch) (t : Session)
    (h : beginSession s bs = some t) :
    t.docket.Perm bs ∧ t.docket.Pairwise (fun a b => a.jurisdiction ≤ b.jurisdiction) := by
  unfold beginSession at h
  split at h
  · cases h
    refine ⟨List.mergeSort_perm _ _, ?_⟩
    let le := fun a b : Batch => decide (a.jurisdiction ≤ b.jurisdiction)
    have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le, decide_eq_true_eq]
      exact fun _ _ _ => Std.le_trans
    have hc : ∀ a b, (le a b || le b a) = true := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => Std.le_total
    simpa [le] using List.pairwise_mergeSort ht hc bs
  · contradiction

/-- Silence or an invalid filing lets the count proceed. An in-order matter
requires withdrawal, votes, reconvening and announcement before advancing. -/
def step (m : Members) (s : Session) (a : Action) : Option Session :=
  match s.docket, s.phase, a with
  | b :: _, .ready, .openNext name =>
    if b.jurisdiction = name then some {s with phase := .opened} else none
  | _ :: _, .opened, .handToTellersAndRead => some {s with phase := .read}
  | _ :: _, .read, .callForObjections => some {s with phase := .called}
  | b :: bs, .called, .clearIfNone =>
    if b.filings.any (inOrder m) then none else some ⟨bs, .ready⟩
  | b :: _, .called, .withdraw =>
    if b.filings.any (inOrder m) then some {s with phase := .separate} else none
  | _ :: _, .separate, .voteOnEveryMatter senate house =>
    if debate senate && debate house then some {s with phase := .voted} else none
  | _ :: _, .voted, .meetAgain => some {s with phase := .reconvened}
  | _ :: bs, .reconvened, .announceDecisions => some ⟨bs, .ready⟩
  | [], .ready, .declareAndRecord => some ⟨[], .declared⟩
  | [], .declared, .dissolve => some ⟨[], .closed⟩
  | _, _, _ => none

theorem chair_cannot_rule (m : Members) (s : Session) : step m s .chairRuling = none := by
  cases s with | mk ds p => cases ds <;> cases p <;> rfl

theorem no_joint_debate (m : Members) (s : Session) : step m s .jointDebate = none := by
  cases s with | mk ds p => cases ds <;> cases p <;> rfl

theorem head_only (m : Members) (b : Batch) (bs : List Batch) (n : String)
    (h : b.jurisdiction ≠ n) : step m ⟨b :: bs, .ready⟩ (.openNext n) = none := by
  simp [step, h]

theorem unresolved_cannot_clear (m : Members) (b : Batch) (bs : List Batch)
    (f : Filing) (hf : f ∈ b.filings) (ho : inOrder m f = true) :
    step m ⟨b :: bs, .called⟩ .clearIfNone = none := by
  have h : b.filings.any (inOrder m) = true := List.any_eq_true.mpr ⟨f, hf, ho⟩
  simp [step, h]

theorem no_advance_in_debate (m : Members) (bs : List Batch) (a : Action)
    (s : Session) (h : step m ⟨bs, .separate⟩ a = some s) :
    s.docket = bs ∧ s.phase = .voted := by
  cases bs <;> cases a <;> simp [step] at h
  rw [← h.2]
  exact ⟨rfl, rfl⟩

theorem dissolution_requires_declaration (m : Members) (s t : Session)
    (h : step m s .dissolve = some t) :
    s.docket = [] ∧ s.phase = .declared := by
  cases s with | mk ds p => cases ds <;> cases p <;> simp_all [step]

/-- § 22. A key identifies one provision or one particular application.
The caller supplies the exact scope of the holding. -/
def remaining (applies struck : Nat → Bool) (key : Nat) : Bool :=
  applies key && !struck key

theorem severability (applies struck : Nat → Bool) (key : Nat)
    (h : struck key = false) : remaining applies struck key = applies key := by
  simp [remaining, h]

end ECRA
