#!/usr/bin/env bash
# Run from the repository root using the pinned Linux toolchain.
set -euo pipefail

lake build
lake test
lake env lean -DwarningAsError=true Audit.lean
for module in Procedure Count Session ECRA Replay; do
  lake env leanchecker -v "$module"
  lake env leanchecker-paranoid -v "$module"
done

# Exercise the real entry point, including rejected inputs.
cli=.lake/build/bin/ecra
check_result() {
  local expected="$1" actual
  shift
  actual=$("$cli" "$@")
  if [[ "$actual" != "$expected" ]]; then
    printf 'For %s, expected "%s" and got "%s"\n' "$*" "$expected" "$actual" >&2
    return 1
  fi
}
check_invalid() {
  local status=0
  "$cli" "$@" >/dev/null 2>&1 || status=$?
  if [[ "$status" -ne 2 ]]; then
    printf 'Expected exit 2 for %s, got %s\n' "$*" "$status" >&2
    return 1
  fi
}
check_result 'Senate 20 | House 87' signatures 100 435
check_result 'Senate 20 | House 86' signatures 99 430
check_result 'Certification | appointed 537 | need 269 | A 269 | B 268 | A
Regularity | appointed 538 | need 270 | A 269 | B 268 | no electoral majority' compare 269 268
check_result '2024 | Election Nov 5 | Certificate by Dec 11 | Electors Dec 17 | Recovery check Dec 25
2025 | Joint session Jan 6 at 1 PM' calendar 2024
check_result '2024 | 51 jurisdictions | appointed 538 | need 270
President | Harris 226 | Trump 312
Vice President | Walz 226 | Vance 312' replay 2024
check_invalid calendar 2025
check_invalid calendar 2020
check_invalid signatures 0 435
check_invalid signatures -1 3
check_invalid compare 4.5 10
check_invalid compare 10001 9
check_invalid replay 1992
echo 'CLI checks passed.'

# Export the named theorems and their transitive dependencies, without the CLI.
work=$(mktemp -d .lake/ecra-check.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mapfile -t roots < <(awk '/^theorem / {print "ECRA." $2}' Procedure.lean Count.lean Session.lean ECRA.lean)
test "${#roots[@]}" -eq 71
printf 'Checking %d theorems and their dependencies.\n' "${#roots[@]}"
lake env leanexport ECRA -- "${roots[@]}" > "$work/proofs.jsonl"
lake env con-ron --verified "$work/proofs.jsonl"
lake env con-leche --verified "$work/proofs.jsonl"
cat > "$work/nanoda.json" <<JSON
{
  "export_file_path": "$work/proofs.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": [],
  "print_success_message": true
}
JSON
lake env nanoda_bin "$work/nanoda.json"
