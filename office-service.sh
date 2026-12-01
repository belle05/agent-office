#!/usr/bin/env bash
# Manage the always-on Agent Office launchd agent (com.agentoffice, port 8787).
# Usage: ./office-service.sh install|restart|stop|status|logs|uninstall
set -euo pipefail
cd "$(dirname "$0")"

LABEL="com.agentoffice"
PLIST_SRC="$(pwd)/launchd/${LABEL}.plist"
PLIST_DST="${HOME}/Library/LaunchAgents/${LABEL}.plist"
TARGET="gui/$(id -u)/${LABEL}"
LOG="${HOME}/Library/Logs/agent-office.log"
PORT=8787

case "${1:-status}" in
  install)
    launchctl bootout "${TARGET}" 2>/dev/null || true
    # free the port from a run.sh / agent-shell instance (LISTEN owner only)
    lsof -ti "tcp:${PORT}" -sTCP:LISTEN | xargs kill 2>/dev/null || true
    sleep 1
    mkdir -p "$(dirname "${PLIST_DST}")"
    sed -e "s|__REPO__|$(pwd)|g" -e "s|__HOME__|${HOME}|g" "${PLIST_SRC}" > "${PLIST_DST}"
    plutil -lint "${PLIST_DST}"
    launchctl bootstrap "gui/$(id -u)" "${PLIST_DST}"
    sleep 3
    "$0" status
    ;;
  restart)
    launchctl kickstart -k "${TARGET}"
    ;;
  stop)
    launchctl bootout "${TARGET}"
    ;;
  uninstall)
    launchctl bootout "${TARGET}" 2>/dev/null || true
    rm -f "${PLIST_DST}"
    ;;
  status)
    launchctl print "${TARGET}" | grep -E "state =|pid =|last exit code|runs =" || echo "${LABEL} not loaded"
    curl -s -m 10 -o /dev/null -w "GET /api/agents -> %{http_code}\n" "http://127.0.0.1:${PORT}/api/agents" || true
    ;;
  logs)
    tail -n 50 "${LOG}"
    ;;
  *)
    echo "usage: $0 install|restart|stop|status|logs|uninstall" >&2
    exit 2
    ;;
esac
