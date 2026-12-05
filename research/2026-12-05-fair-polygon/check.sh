#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf 'Usage: bash check.sh /path/to/pinned/formal-conjectures\n' >&2
  exit 2
fi

package=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
project=$(cd -- "$1" && pwd)
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
[[ $(git -C "$project" rev-parse HEAD) == "$fc_pin" ]]
[[ $(git -C "$project/.lake/packages/mathlib" rev-parse HEAD) == "$mathlib_pin" ]]

audit_dir=$(mktemp -d)
cleanup() {
  rm -f -- "$audit_dir/LaguerreCells.lean" "$audit_dir/FairPolygonCentral.lean"
  rmdir -- "$audit_dir"
}
trap cleanup EXIT

check_module() {
  local module=$1 namespace=$2 source audit theorem report
  local -a theorems
  source="$package/$module.lean"
  audit="$audit_dir/$module.lean"
  mapfile -t theorems < <(sed -nE 's/^(theorem|lemma) ([[:alnum:]_]+).*/\2/p' "$source")
  [[ ${#theorems[@]} -gt 0 ]]
  cp -- "$source" "$audit"
  for theorem in "${theorems[@]}"; do
    printf '\n#print axioms %s.%s\n' "$namespace" "$theorem" >> "$audit"
  done
  report=$(cd -- "$project" && lake env lean -DautoImplicit=false "$audit")
  printf '%s\n' "$report"
  for theorem in "${theorems[@]}"; do
    local name="'$namespace.$theorem'"
    local allowed='(propext|Classical\.choice|Quot\.sound)'
    grep -Eq "^${name//./\\.} (does not depend on any axioms|depends on axioms: \[$allowed(, $allowed)*\])$" <<< "$report"
  done
}

check_module LaguerreCells FairPolygon
check_module FairPolygonCentral FairPolygonCentral
