#!/usr/bin/env bash
# Reports every `sorry` in the library, and rejects added axioms, `native_decide`, and files of
# the library missing from both public entry points.
#
# The checks are textual. A `sorry` is counted when it stands as a proof: alone on its line, or
# after `:=`, `by` or `exact`. A textual check can be evaded; the check that cannot is
# `scripts/AxiomReport.lean`, which asks Lean which theorems depend on `sorryAx`. Mentions of the word in comments and docstrings are not counted.
# Exit status is 1 for a forbidden construct, 2 if the library cannot be found, and never
# nonzero for a `sorry`.
set -u
status=0
files="Dyson Dyson.lean"

# Run from the root of the repository, wherever the script is called from, and refuse to report
# on a place that is not the library: a search that finds no file must not read as "no sorry".
cd "$(dirname "$0")/.." || { echo "error: cannot find the repository root"; exit 2; }
if [ ! -d Dyson ] || [ ! -f Dyson.lean ]; then
  echo "error: Dyson/ and Dyson.lean not found in $(pwd)"
  exit 2
fi
if [ -z "$(find Dyson -name '*.lean' -print -quit)" ]; then
  echo "error: no Lean file under Dyson/"
  exit 2
fi

echo "== sorry report =="
pattern='^[[:space:]]*sorry[[:space:]]*$|:=[[:space:]]*sorry([[:space:]]|$)|(by|exact)[[:space:]]+sorry([[:space:]]|$)'
# grep exits with 0 for a match, 1 for none, and 2 or more if it could not search.
found=$(grep -rnE --include='*.lean' "$pattern" $files)
code=$?
if [ $code -ge 2 ]; then
  echo "error: the search for sorry failed (grep exit status $code)"
  exit 2
fi
if [ -n "$found" ]; then echo "$found"; else echo "none"; fi
echo "lines containing sorry: $(printf '%s' "$found" | grep -c .)"

echo "== forbidden constructs (axiom, native_decide) =="
grep -rnE --include='*.lean' '^[[:space:]]*((private|protected|public|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]|native_decide' $files
code=$?
if [ $code -eq 0 ]; then
  echo "error: axioms and native_decide are not allowed in this library"
  status=1
elif [ $code -eq 1 ]; then
  echo "none"
else
  echo "error: the search for forbidden constructs failed (grep exit status $code)"
  exit 2
fi
echo "== modules missing from the public imports =="
# Dyson re-exports Core, so both lists contribute to the full library.
if ! grep -qE '^public import Dyson\.Core[[:space:]]*$' Dyson.lean; then
  echo "error: Dyson.lean must publicly import Dyson.Core"
  status=1
fi
missing=0
while IFS= read -r file; do
  module=$(printf '%s' "${file%.lean}" | tr '/' '.')
  if ! grep -qE "^public import ${module//./\\.}[[:space:]]*$" Dyson.lean Dyson/Core.lean; then
    echo "$file"
    missing=1
  fi
done < <(find Dyson -name '*.lean' | sort)
if [ $missing -eq 0 ]; then
  echo "none"
else
  echo "error: these files are not publicly imported by Dyson.lean or Dyson/Core.lean"
  status=1
fi
exit $status
