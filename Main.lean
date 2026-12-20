import Replay

open ECRA

private def usage : String :=
  "Usage\n  ecra signatures <sworn senators> <sworn representatives>\n" ++
  "  ecra calendar <presidential election year>\n  ecra compare <A votes> <B votes>\n" ++
  "  ecra replay 2024\n\ncompare adds one disputed seat to the two tallies."

private def natural (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw "Expected a nonnegative integer."

private def label (n : Option Candidate) : String :=
  match n with
  | some 1 => "A"
  | some 2 => "B"
  | _ => "no electoral majority"

private def scenario (a b : Nat) (g : Ground) : String :=
  let seats := comparison a b g
  let name := if g = .certification then "Certification" else "Regularity"
  s!"{name} | appointed {base seats} | need {majority (base seats)} | " ++
    s!"A {tally .president seats 1} | B {tally .president seats 2} | " ++
    label (winner .president seats)

private def query (args : List String) : Except String String := do
  match args with
  | ["signatures", s, h] =>
    let ns ← natural s
    let nh ← natural h
    if ns == 0 || nh == 0 then throw "Supply positive chamber sizes."
    return s!"Senate {fifth ns} | House {fifth nh}"
  | ["calendar", y] =>
    let year ← natural y
    if year < 2024 || year % 4 != 0 then throw "Supply an election year from 2024, divisible by 4."
    let n := novemberFirst year
    return s!"{year} | Election Nov {electionDay n} | Certificate by Dec {certificateDay n} | " ++
      s!"Electors Dec {meetingDay n} | Recovery check Dec {recoveryDay n}\n" ++
      s!"{year + 1} | Joint session Jan 6 at 1 PM"
  | ["compare", x, y] =>
    let a ← natural x
    let b ← natural y
    if a + b > 10000 then throw "This demo accepts at most 10,000 undisputed votes."
    return scenario a b .certification ++ "\n" ++ scenario a b .regularity
  | ["replay", "2024"] =>
    let some (r, h, t, w, v) := Replay.replay | throw "Review required."
    return s!"2024 | {Replay.rows.length} jurisdictions | appointed {r.appointed} | need {r.needed}\n" ++
      s!"President | Harris {h} | Trump {t}\nVice President | Walz {w} | Vance {v}"
  | ["--help"] | ["-h"] => return usage
  | _ => throw usage

def main (args : List String) : IO UInt32 := do
  match query args with
  | .ok result => IO.println result; return 0
  | .error err => IO.eprintln err; return 2
