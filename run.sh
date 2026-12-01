#!/usr/bin/env bash
# Fixed launcher for Cursor Office.
# Always starts a clean instance: stops any old server on the port, then runs.
# Usage:
#   ./run.sh                 # default (24h window, opens browser)
#   ./run.sh --hours 48      # pass any cursor_office.py flags through
#   PORT=9000 ./run.sh       # use a different port
#
# For an always-on server use the launchd agent instead (./office-service.sh install):
# processes started from Cursor agent shells share the shell's process group and are
# killed when Cursor recycles that shell, even under nohup.
set -euo pipefail
cd "$(dirname "$0")"

PORT="${PORT:-8787}"
LAUNCHD_TARGET="gui/$(id -u)/com.agentoffice"

if [ "${PORT}" = "8787" ] && launchctl print "${LAUNCHD_TARGET}" >/dev/null 2>&1; then
  echo "Port 8787 is managed by launchd (${LAUNCHD_TARGET}); restarting it there instead."
  exec launchctl kickstart -k "${LAUNCHD_TARGET}"
fi

# LISTEN only: without it lsof also matches browser/Cursor processes connected to the port
if lsof -ti "tcp:${PORT}" -sTCP:LISTEN >/dev/null 2>&1; then
  echo "Stopping existing server on port ${PORT}..."
  lsof -ti "tcp:${PORT}" -sTCP:LISTEN | xargs kill -9 2>/dev/null || true
  sleep 1
fi

echo "Starting Cursor Office on http://127.0.0.1:${PORT}  (Ctrl+C to stop)"
exec python3 -u cursor_office.py --port "${PORT}" "$@"
