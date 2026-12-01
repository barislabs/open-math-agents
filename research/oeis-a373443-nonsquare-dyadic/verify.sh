#!/usr/bin/env bash
set -euo pipefail

# Pass a checkout of upstream at the pin below, with tools/oma.sh setup complete.
here="$(cd "$(dirname "$0")" && pwd)"
checkout="$(cd "${1:?Pass the path to the prepared upstream checkout}" && pwd)"
pin=473f028f903cbb7796c7d9ead4797a213dac33e9
id=oeis-a373443.R1.H2.R1.H1.R1
source_file="$here/$id.lean"
submission="$checkout/reductions/$id.lean"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$pin" ]] || {
  printf 'Expected upstream commit %s\n' "$pin" >&2
  exit 1
}
if [[ -e "$submission" ]]; then
  cmp -- "$source_file" "$submission"
else
  cp -- "$source_file" "$submission"
fi

cd "$checkout"
bash tools/oma.sh check "$id"
python3 - "$id" <<'PY'
import json
import pathlib
import sys

verdict = json.loads(pathlib.Path('.oma/verdict.json').read_text(encoding='utf-8'))
if verdict.get('file') != f'reductions/{sys.argv[1]}.lean' or verdict.get('verdict') != 'accepted':
    raise SystemExit(verdict)
print(verdict['reason'])
PY
