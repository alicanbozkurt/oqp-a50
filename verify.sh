#!/bin/sh
set -eu
here=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
if command -v python3 >/dev/null 2>&1; then
    exec python3 -I -B "$here/verification/verify.py" "$@"
fi
exec python -I -B "$here/verification/verify.py" "$@"
