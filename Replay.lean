import ECRA

/-!
# National Archives 2024 totals
https://www.archives.gov/electoral-college/2024

Only the numbers and state names are historical data. The administrative
records, pairings of individual ballots and uncontested session are fixtures.
-/
namespace ECRA.Replay

structure Row where
  state : String
  total : Nat
  harris : Nat
  trump : Nat
  walz : Nat
  vance : Nat
  deriving Repr

def rows : List Row := [
  ⟨"Alabama", 9, 0, 9, 0, 9⟩,
  ⟨"Alaska", 3, 0, 3, 0, 3⟩,
  ⟨"Arizona", 11, 0, 11, 0, 11⟩,
  ⟨"Arkansas", 6, 0, 6, 0, 6⟩,
  ⟨"California", 54, 54, 0, 54, 0⟩,
  ⟨"Colorado", 10, 10, 0, 10, 0⟩,
  ⟨"Connecticut", 7, 7, 0, 7, 0⟩,
  ⟨"Delaware", 3, 3, 0, 3, 0⟩,
  ⟨"District of Columbia", 3, 3, 0, 3, 0⟩,
  ⟨"Florida", 30, 0, 30, 0, 30⟩,
  ⟨"Georgia", 16, 0, 16, 0, 16⟩,
  ⟨"Hawaii", 4, 4, 0, 4, 0⟩,
  ⟨"Idaho", 4, 0, 4, 0, 4⟩,
  ⟨"Illinois", 19, 19, 0, 19, 0⟩,
  ⟨"Indiana", 11, 0, 11, 0, 11⟩,
  ⟨"Iowa", 6, 0, 6, 0, 6⟩,
  ⟨"Kansas", 6, 0, 6, 0, 6⟩,
  ⟨"Kentucky", 8, 0, 8, 0, 8⟩,
  ⟨"Louisiana", 8, 0, 8, 0, 8⟩,
  ⟨"Maine", 4, 3, 1, 3, 1⟩,
  ⟨"Maryland", 10, 10, 0, 10, 0⟩,
  ⟨"Massachusetts", 11, 11, 0, 11, 0⟩,
  ⟨"Michigan", 15, 0, 15, 0, 15⟩,
  ⟨"Minnesota", 10, 10, 0, 10, 0⟩,
  ⟨"Mississippi", 6, 0, 6, 0, 6⟩,
  ⟨"Missouri", 10, 0, 10, 0, 10⟩,
  ⟨"Montana", 4, 0, 4, 0, 4⟩,
  ⟨"Nebraska", 5, 1, 4, 1, 4⟩,
  ⟨"Nevada", 6, 0, 6, 0, 6⟩,
  ⟨"New Hampshire", 4, 4, 0, 4, 0⟩,
  ⟨"New Jersey", 14, 14, 0, 14, 0⟩,
  ⟨"New Mexico", 5, 5, 0, 5, 0⟩,
  ⟨"New York", 28, 28, 0, 28, 0⟩,
  ⟨"North Carolina", 16, 0, 16, 0, 16⟩,
  ⟨"North Dakota", 3, 0, 3, 0, 3⟩,
  ⟨"Ohio", 17, 0, 17, 0, 17⟩,
  ⟨"Oklahoma", 7, 0, 7, 0, 7⟩,
  ⟨"Oregon", 8, 8, 0, 8, 0⟩,
  ⟨"Pennsylvania", 19, 0, 19, 0, 19⟩,
  ⟨"Rhode Island", 4, 4, 0, 4, 0⟩,
  ⟨"South Carolina", 9, 0, 9, 0, 9⟩,
  ⟨"South Dakota", 3, 0, 3, 0, 3⟩,
  ⟨"Tennessee", 11, 0, 11, 0, 11⟩,
  ⟨"Texas", 40, 0, 40, 0, 40⟩,
  ⟨"Utah", 6, 0, 6, 0, 6⟩,
  ⟨"Vermont", 3, 3, 0, 3, 0⟩,
  ⟨"Virginia", 13, 13, 0, 13, 0⟩,
  ⟨"Washington", 12, 12, 0, 12, 0⟩,
  ⟨"West Virginia", 4, 0, 4, 0, 4⟩,
  ⟨"Wisconsin", 10, 0, 10, 0, 10⟩,
  ⟨"Wyoming", 3, 0, 3, 0, 3⟩]

def opening : Opening := ⟨6,780,true,true,2,2,true⟩

def slate (r : Row) : StateFile :=
  let who := executive (r.state == "District of Columbia") none
  let cert : Certificate := ⟨1, who, -6, true, true, true, 1⟩
  let p := List.replicate r.harris 1 ++ List.replicate r.trump 2
  let v := List.replicate r.walz 3 ++ List.replicate r.vance 4
  let slots := (p.zip v).map fun (a,b) => Slot.certified 1 ⟨⟨some a, []⟩, ⟨some b, []⟩, []⟩
  ⟨r.state, r.total, who, [cert], [], true, slots⟩

def files := rows.map slate

def roster := rows.map fun r => (r.state, r.total)

def uncontested (name : String) : List Action :=
  [.openNext name, .handToTellersAndRead, .callForObjections, .clearIfNone]

def trace : List Action :=
  rows.flatMap (fun r => uncontested r.state) ++ [.declareAndRecord, .dissolve]

/-- No signatures are submitted. The assumed membership therefore cannot
change the replay. The data check counts the two offices independently. -/
def replay : Option (Outcome × Nat × Nat × Nat × Nat) := do
  guard (rows.all (fun r => r.harris + r.trump == r.total && r.walz + r.vance == r.total))
  let tallyResult ← auditCount full opening roster files trace
  let states ← files.mapM (stateSeats full)
  let ss := states.flatten
  return (tallyResult, tally .president ss 1, tally .president ss 2,
    tally .vicePresident ss 3, tally .vicePresident ss 4)

end ECRA.Replay
