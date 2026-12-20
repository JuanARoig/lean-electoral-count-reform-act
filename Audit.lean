import Lean
import Replay

open Lean

-- Inspect every theorem and axiom in every project library module, including
-- generated lemmas. The executable and the empirical tests are separate.
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in #[`Procedure, `Count, `Session, `ECRA, `Replay] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c.isTheorem || c.isAxiom then
        let deps ← collectAxioms c.name
        for ax in deps do
          unless allowed.contains ax do
            throwError "{c.name} depends on forbidden axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No theorems found"
  logInfo m!"Checked axiom dependencies of {checked} declarations."

#print axioms ECRA.timely_relief_supersedes
#print axioms ECRA.alphabetical_docket
#print axioms ECRA.no_unilateral_result
#print axioms ECRA.exact_entitlement
#print axioms ECRA.winner_iff
#print axioms ECRA.reordered_winner
#print axioms ECRA.grounds_change_result_iff
#print axioms ECRA.pivotal_269
