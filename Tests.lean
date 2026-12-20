import Replay

open ECRA

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (name : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{name} expected {repr expected}, got {repr actual}")

/-- Cross multiplication gives an independent specification for the rounded thresholds. -/
private def signatureTests : IO Nat := do
  let mut tried := 0
  for s in [:102] do
    for h in [:437] do
      checkEq "signatures" (signatures full ⟨s,h⟩)
        (decide (100 ≤ 5*s ∧ 435 ≤ 5*h ∧ s ≤ 100 ∧ h ≤ 435))
      tried := tried + 1
  for n in [1:539] do
    for k in [:n+2] do
      checkEq "variable chamber" (decide (fifth n ≤ k)) (decide (n ≤ 5*k))
      tried := tried + 1
  return tried

private def filingTests : IO Nat := do
  let flags := [false,true]
  let mut tried := 0
  for kind in [Matter.certification, .regularity, .otherGround, .question] do
    for written in flags do
      for clear in flags do
        for plain in flags do
          for s in flags do
            for h in flags do
              for k in [Members.mk 20 87, ⟨19,87⟩, ⟨20,86⟩, ⟨100,435⟩] do
                let f : Filing := ⟨kind,written,k,clear,plain,s,h⟩
                let enough := decide (20 ≤ k.senate ∧ 87 ≤ k.house)
                let ok := written && enough && (kind == .question ||
                  (kind != .otherGround && clear && plain))
                checkEq "form" (inOrder full f) ok
                checkEq "concurrence" (sustained full f) (ok && s && h)
                checkEq "ground I" (blocked full .certification [f])
                  (ok && s && h && kind == .certification)
                checkEq "ground II" (blocked full .regularity [f])
                  (ok && s && h && kind == .regularity)
                tried := tried + 1
  let f := both .certification
  checkEq "one vote in each chamber on different filings"
    (blocked full .certification [{f with senateSustains := false}, {f with houseSustains := false}])
    false
  return tried

private def tallyTests : IO Nat := do
  let mut tried := 0
  -- Every two-candidate division of 537 other votes under either ground.
  for a in [:538] do
    let b := 537 - a
    for g in [Ground.certification, .regularity] do
      let ss := comparison a b g
      let n := if g = .certification then 537 else 538
      checkEq "appointed" (base ss) n
      checkEq "A" (tally .president ss 1) a
      checkEq "B" (tally .president ss 2) b
      let winnerP := if 2*a > n then some 1 else if 2*b > n then some 2 else none
      let winnerV := if 2*a > n then some 3 else if 2*(n-a) > n then some 4 else none
      checkEq "President" (winner .president ss) winnerP
      checkEq "Vice President" (winner .vicePresident ss) winnerV
      tried := tried + 1
  checkEq "empty" (result []) ⟨0,1,none,none⟩
  checkEq "different results" (result [.appointed (some 1) (some 2), .missing,
    .appointed (some 1) none, .appointed (some 2) (some 3)]) ⟨3,2,some 1,none⟩
  return tried

private def procedureTests : IO Unit := do
  let e : Extension := ⟨true,true,true,true,true,true⟩
  checkEq "valid modified period" (appointmentTiming true false true e) true
  checkEq "late change" (appointmentTiming true false true {e with priorLaw := false}) false
  checkEq "DC" (executive true none) .dcMayor
  let c : Certificate := ⟨10, .governor, -6, true, true, true, 1⟩
  checkEq "executive deadline" (issuedUnderA1 .governor c) true
  checkEq "too late" (issuedUnderA1 .governor {c with issued := -5}) false
  checkEq "no seal" (properForm {c with stateSeal := false}) false
  checkEq "wrong issuer" (issuedUnderA1 .dcMayor c) false
  checkEq "late delivery" (executiveDelivery true true 6 1) false
  checkEq "two timely remedies" (controllingCertificate .governor [c] [⟨-1,3⟩,⟨-2,2⟩]) none
  checkEq "order on meeting day" (controllingCertificate .governor [c] [⟨0,9⟩]) (some 10)
  checkEq "court replacement" (controllingCertificate .governor [c] [⟨-1,9⟩]) (some 9)
  checkEq "records" (archive true true false) false
  let p : Proceeding := ⟨true,true,true,true,2,1,true,true⟩
  checkEq "expedited panel" (expeditedApplies p && panelAndVenue p) true
  checkEq "certiorari denied" (directReview p true true false) false
  checkEq "direct review" (directReview p true true true) true
  checkEq "last pre-meeting day" (remandTarget (-1)) true
  checkEq "meeting day" (remandTarget 0) false
  checkEq "both responses" (recoveryDuties ⟨true,false,false,false,true⟩
    ⟨true,true,true,true⟩) true
  checkEq "wrong mix" (panelAndVenue {p with circuitJudges := 1, districtJudges := 2}) false
  let packets : List Packet := route.map fun d => ⟨true,true,true,true,true,d⟩
  checkEq "delivery order immaterial" (sentCorrectly packets.reverse true true true) true
  checkEq "one copy missing" (sentCorrectly packets.tail true true true) false
  checkEq "same official only" (sentCorrectly
    (packets.map fun b => { b with destination := .statePublic }) true true true) false
  checkEq "reserve" (recovery ⟨true,false,false,true,false⟩) (some .senatePresident,none)
  checkEq "absent" (recovery ⟨true,false,false,false,true⟩) (some .archivist,some .archivist)
  checkEq "Sunday limit" (recess 1 true true true 800 3480) true
  checkEq "one minute over" (recess 1 true true true 800 3481) false
  let ss : List Speech := (List.range 24).map fun i => ⟨i, decide (i < 12), 300⟩
  checkEq "two hours" (debate ss) true
  checkEq "one second over budget" (debate (⟨30,true,1⟩ :: ss)) false
  checkEq "per member" (debate [⟨1,true,301⟩]) false
  checkEq "repeat" (debate [⟨1,true,1⟩,⟨1,false,1⟩]) false

private def integratedTests : IO Unit := do
  let cert : Certificate := ⟨7,.governor,-6,true,true,true,1⟩
  let r : Return := ⟨⟨some 1, []⟩, ⟨some 3, []⟩, []⟩
  let f : StateFile := ⟨"Example",3,.governor,[cert],[],true,
    [.certified 7 r, .certified 7 r, .replacement 7 ⟨true,true,true⟩ r]⟩
  let file := fun slots => {f with slots := slots}
  let initial : List Action := [.openNext "Example", .handToTellersAndRead, .callForObjections]
  let finish : List Action := [.declareAndRecord, .dissolve]
  let plain := initial ++ [.clearIfNone] ++ finish
  let debateTrace := initial ++ [.withdraw, .voteOnEveryMatter [] [], .meetAgain, .announceDecisions]
    ++ finish
  let run := fun state => auditCount full Replay.opening [("Example",3)] [state]
  checkEq "lawful vacancy replacement" (run f plain) (some ⟨3,2,some 1,some 3⟩)
  checkEq "failed appointment" (run (file [.certified 7 r,.missing,.missing]) plain)
    (some ⟨1,1,some 1,some 3⟩)
  checkEq "unclear record" (run (file [.certified 7 r,.unresolved,.missing]) plain) none
  checkEq "court changed ID" (run {f with orders := [⟨-1,8⟩]} plain) none
  checkEq "wrong seat count" (run (file [.missing]) plain) none
  checkEq "chair" (run f (.chairRuling :: plain)) none
  let r₁ := {r with certifications := [both .certification, both .certification]}
  let r₂ := {r with president := ⟨some 1, [both .regularity]⟩}
  let f₁ := file [.certified 7 r₁,.certified 7 r,.missing]
  let f₂ := file [.certified 7 r₂,.certified 7 r,.missing]
  checkEq "no double subtraction" (run f₁ debateTrace) (some ⟨1,1,some 1,some 3⟩)
  checkEq "one office only" (run f₂ debateTrace) (some ⟨2,2,none,some 3⟩)
  checkEq "skip debate" (run f₁ plain) none
  checkEq "skip announcement" (run f₁ (initial ++ [.withdraw, .voteOnEveryMatter [] [],
    .meetAgain, .declareAndRecord, .dissolve])) none
  checkEq "contested replacement" (run
    (file [.replacement 7 ⟨true,true,true⟩ r₂,.missing,.missing]) debateTrace) none
  checkEq "wrong first state" (auditCount full Replay.opening Replay.roster Replay.files
    (.openNext "Alaska" :: Replay.trace)) none
  checkEq "NARA" Replay.replay (some (⟨538,270,some 2,some 4⟩,226,312,226,312))

def main : IO Unit := do
  let a ← signatureTests
  let b ← filingTests
  let c ← tallyTests
  procedureTests
  integratedTests
  IO.println s!"Passed {a} signature cases, {b} filing cases and {c} two-candidate counts."
  IO.println "Procedure tests and the 51-jurisdiction 2024 replay passed."
