#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}
(ulimit -S -s 262144) 2>/dev/null && ulimit -S -s 262144 || { (ulimit -S -s 65520) 2>/dev/null && ulimit -S -s 65520 || true; }
"$LEAN" --version
"$LEAN" -DwarningAsError=true BWTFinitary.lean
python3 check.py
python3 entropy_certificate.py
