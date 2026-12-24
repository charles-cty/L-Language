#!/usr/bin/env bash
set -eu
exec "$METER_CC" "$@" "$(dirname "$0")/meter.c" \
    -fno-builtin-memmove -Wl,--wrap=malloc,--wrap=calloc,--wrap=free,--wrap=memmove
