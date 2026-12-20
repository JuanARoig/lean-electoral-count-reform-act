import Init

/-!
# Objections and tabulation
3 U.S.C. § 15(d)–(e), as amended by § 109, and the Twelfth Amendment.
All lists of objections are scoped to the affected seat or individual vote.
The input supplies the two chambers' separate decisions on each filing.
-/
namespace ECRA

/-- Duly chosen and sworn membership, or verified distinct signatures. -/
structure Members where
  senate : Nat
  house : Nat
  deriving Repr, DecidableEq

def fifth (n : Nat) : Nat := (n + 4) / 5

theorem fifth_exact (n k : Nat) : fifth n ≤ k ↔ n ≤ 5 * k := by
  unfold fifth
  omega

theorem fifth_minimal {n : Nat} (h : 0 < n) :
    5 * (fifth n - 1) < n ∧ n ≤ 5 * fifth n := by
  unfold fifth
  omega

/-- Reject impossible counts instead of interpreting them as extra support. -/
def signatures (m k : Members) : Bool :=
  decide (fifth m.senate ≤ k.senate ∧ k.senate ≤ m.senate ∧
          fifth m.house ≤ k.house ∧ k.house ≤ m.house)

theorem signatures_exact (m k : Members) :
    signatures m k = true ↔
      m.senate ≤ 5 * k.senate ∧ k.senate ≤ m.senate ∧
      m.house ≤ 5 * k.house ∧ k.house ≤ m.house := by
  simp [signatures, fifth_exact]

inductive Matter where
  | certification  -- § 15(d)(2)(B)(ii)(I)
  | regularity     -- § 15(d)(2)(B)(ii)(II)
  | otherGround    -- an objection outside the statutory list
  | question       -- a procedural question, distinct from an objection
  deriving Repr, DecidableEq

structure Filing where
  matter : Matter
  written : Bool
  signedBy : Members
  clearConcise : Bool
  withoutArgument : Bool
  senateSustains : Bool
  houseSustains : Bool
  deriving Repr, DecidableEq

def inOrder (m : Members) (f : Filing) : Bool :=
  f.written && signatures m f.signedBy &&
    match f.matter with
    | .certification | .regularity => f.clearConcise && f.withoutArgument
    | .otherGround => false
    | .question => true

def sustained (m : Members) (f : Filing) : Bool :=
  inOrder m f && f.senateSustains && f.houseSustains

theorem separate_concurrence (m : Members) (f : Filing) :
    sustained m f = true ↔
      inOrder m f = true ∧ f.senateSustains = true ∧ f.houseSustains = true := by
  simp [sustained, and_assoc]

theorem unsupported_ground (m : Members) (f : Filing) (h : f.matter = .otherGround) :
    sustained m f = false := by
  simp [sustained, inOrder, h]

theorem question_in_order (m : Members) (f : Filing) (h : f.matter = .question) :
    inOrder m f = true ↔ f.written = true ∧ signatures m f.signedBy = true := by
  simp [inOrder, h]

inductive Ground where
  | certification
  | regularity
  deriving Repr, DecidableEq

def allegation : Ground → Matter
  | .certification => .certification
  | .regularity => .regularity

/-- One filing must satisfy every test. Separate filings cannot pool support. -/
def blocked (m : Members) (g : Ground) (fs : List Filing) : Bool :=
  fs.any fun f => decide (f.matter = allegation g) && sustained m f

theorem blocked_iff (m : Members) (g : Ground) (fs : List Filing) :
    blocked m g fs = true ↔ ∃ f ∈ fs, f.matter = allegation g ∧
      inOrder m f = true ∧ f.senateSustains = true ∧ f.houseSustains = true := by
  simp [blocked, List.any_eq_true, separate_concurrence]

theorem question_never_blocks (m : Members) (g : Ground) (fs : List Filing)
    (f : Filing) (h : f.matter = .question) :
    blocked m g (f :: fs) = blocked m g fs := by
  cases g <;> simp [blocked, h, allegation]

theorem one_chamber_insufficient (m : Members) (g : Ground) (fs : List Filing)
    (f : Filing) (h : f.senateSustains = false ∨ f.houseSustains = false) :
    blocked m g (f :: fs) = blocked m g fs := by
  rcases h with h | h <;> simp [blocked, sustained, h]

inductive Office where
  | president
  | vicePresident
  deriving Repr, DecidableEq

abbrev Candidate := Nat

/-- An absent vote and a rejected vote both contribute zero to a candidate. -/
structure Ballot where
  choice : Option Candidate
  challenges : List Filing := []
  deriving Repr, DecidableEq

structure Return where
  president : Ballot
  vicePresident : Ballot
  certifications : List Filing := []
  deriving Repr, DecidableEq

/-- A slot in the statutory entitlement. Removal affects both offices exactly once. -/
inductive Seat where
  | missing
  | removed
  | appointed (president vicePresident : Option Candidate)
  deriving Repr, DecidableEq

def accepted (m : Members) (b : Ballot) : Option Candidate :=
  if blocked m .regularity b.challenges then none else b.choice

def certifiedSeat (m : Members) (r : Return) : Seat :=
  if blocked m .certification r.certifications then .removed
  else .appointed (accepted m r.president) (accepted m r.vicePresident)

def weight : Seat → Nat
  | .appointed .. => 1
  | _ => 0

def ballotFor (o : Office) : Seat → Option Candidate
  | .appointed p v => match o with
    | .president => p
    | .vicePresident => v
  | _ => none

theorem certification_controls_weight (m : Members) (r : Return) :
    weight (certifiedSeat m r) = 0 ↔ blocked m .certification r.certifications = true := by
  unfold certifiedSeat
  split <;> simp_all [weight]

theorem rejection_is_local (m : Members) (r : Return)
    (hc : blocked m .certification r.certifications = false)
    (hp : blocked m .regularity r.president.challenges = true) :
    certifiedSeat m r = .appointed none (accepted m r.vicePresident) := by
  simp [certifiedSeat, accepted, hc, hp]

theorem regular_votes_protected (m : Members) (r : Return)
    (hc : blocked m .certification r.certifications = false)
    (hp : blocked m .regularity r.president.challenges = false)
    (hv : blocked m .regularity r.vicePresident.challenges = false) :
    certifiedSeat m r = .appointed r.president.choice r.vicePresident.choice := by
  simp [certifiedSeat, accepted, hc, hp, hv]

def base : List Seat → Nat
  | [] => 0
  | s :: ss => weight s + base ss

/-- Disjoint categories prevent double subtraction, even with repeated objections. -/
theorem adjusted_base (ss : List Seat) :
    base ss + ss.count .missing + ss.count .removed = ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [base, weight] <;> omega

theorem base_append (xs ys : List Seat) : base (xs ++ ys) = base xs + base ys := by
  induction xs <;> simp_all [base, Nat.add_assoc]

theorem base_replicate (n : Nat) (s : Seat) : base (List.replicate n s) = n * weight s := by
  induction n <;> simp_all [base, List.replicate_succ, Nat.succ_mul, Nat.add_comm]

def majority (n : Nat) : Nat := n / 2 + 1

theorem majority_exact (n k : Nat) : majority n ≤ k ↔ n < 2 * k := by
  unfold majority
  omega

/-- Losing one appointment lowers the target exactly at a positive even base. -/
theorem one_seat_effect {n : Nat} (h : 0 < n) :
    majority (n - 1) < majority n ↔ n % 2 = 0 := by
  unfold majority
  omega

theorem one_vote_effect (m : Members) (r : Return) (ss : List Seat)
    (hc : blocked m .certification r.certifications = false) :
    majority (base (certifiedSeat m r :: ss)) = majority (1 + base ss) := by
  simp [base, certifiedSeat, hc, weight]

def choices (o : Office) (ss : List Seat) := ss.filterMap (ballotFor o)

def tally (o : Office) (ss : List Seat) (c : Candidate) : Nat := (choices o ss).count c

def wins (o : Office) (ss : List Seat) (c : Candidate) : Bool :=
  decide (majority (base ss) ≤ tally o ss c)

/-- An electoral majority only. A contingent election is a separate procedure. -/
def winner (o : Office) (ss : List Seat) : Option Candidate :=
  (choices o ss).eraseDups.find? (wins o ss)

theorem choices_bounded (o : Office) (ss : List Seat) : (choices o ss).length ≤ base ss := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    unfold choices at *
    cases s with
    | missing | removed => simpa [List.filterMap_cons, ballotFor, base, weight] using ih
    | appointed p v =>
      cases o <;> simp only [base, weight, List.filterMap_cons, ballotFor] at *
      · cases p <;> simp only [List.length_cons] <;> omega
      · cases v <;> simp only [List.length_cons] <;> omega

theorem distinct_tallies (a b : Candidate) (h : a ≠ b) (cs : List Candidate) :
    cs.count a + cs.count b ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split <;> split <;> grind

theorem majority_unique (o : Office) (ss : List Seat) {a b : Candidate}
    (ha : wins o ss a = true) (hb : wins o ss b = true) : a = b := by
  by_cases h : a = b
  · exact h
  have h₁ := distinct_tallies a b h (choices o ss)
  have h₂ := choices_bounded o ss
  simp only [wins, decide_eq_true_eq, majority_exact, tally] at ha hb
  omega

theorem winner_iff (o : Office) (ss : List Seat) (c : Candidate) :
    winner o ss = some c ↔ base ss < 2 * tally o ss c := by
  have eq : wins o ss c = true ↔ base ss < 2 * tally o ss c := by
    simp [wins, majority_exact]
  rw [← eq]
  constructor
  · exact List.find?_some
  · intro hc
    cases h : winner o ss with
    | some d => exact congrArg some (majority_unique o ss (List.find?_some h) hc)
    | none =>
      have pos : (choices o ss).count c > 0 := by
        have := eq.mp hc
        unfold tally at this
        omega
      exact False.elim (List.find?_eq_none.mp h c (List.mem_eraseDups.mpr (List.count_pos_iff.mp pos)) hc)

theorem no_winner_iff (o : Office) (ss : List Seat) :
    winner o ss = none ↔ ∀ c, 2 * tally o ss c ≤ base ss := by
  constructor
  · intro hn c
    have := winner_iff o ss c
    rw [hn] at this
    simp at this
    exact this
  · intro h
    cases he : winner o ss with
    | none => rfl
    | some c =>
      have := (winner_iff o ss c).mp he
      have := h c
      omega

theorem reordered_base {ss ts : List Seat} (h : ss.Perm ts) : base ss = base ts := by
  have a := adjusted_base ss
  have b := adjusted_base ts
  rw [h.count_eq .missing, h.count_eq .removed, h.length_eq] at a
  omega

theorem reordered_tally (o : Office) {ss ts : List Seat} (h : ss.Perm ts) (c : Candidate) :
    tally o ss c = tally o ts c :=
  (h.filterMap (ballotFor o)).count_eq c

/-- The docket has a prescribed order, but once the seats are resolved even
the choice of which candidate to test first cannot change the answer. -/
theorem reordered_winner (o : Office) {ss ts : List Seat} (h : ss.Perm ts) :
    winner o ss = winner o ts := by
  cases hw : winner o ss with
  | none =>
    apply Eq.symm
    rw [no_winner_iff] at hw ⊢
    intro c
    rw [← reordered_tally o h, ← reordered_base h]
    exact hw c
  | some c =>
    apply Eq.symm
    rw [winner_iff] at hw ⊢
    rwa [← reordered_tally o h, ← reordered_base h]

/-- Fix all other seats. Exactly when can the same missing candidate vote
change the winner solely because the grounds for exclusion differ? -/
theorem grounds_change_result_iff (ss : List Seat) (c : Candidate) (v : Option Candidate) :
    (winner .president (.removed :: ss) = some c ∧
      winner .president (.appointed none v :: ss) ≠ some c) ↔
    base ss + 1 = 2 * tally .president ss c := by
  simp only [Ne, winner_iff, base, weight, tally, choices, List.filterMap_cons, ballotFor]
  omega

end ECRA
