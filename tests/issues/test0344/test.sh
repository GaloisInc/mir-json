#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../common.sh"

expect_no_panic \
  saw-rustc --edition=2021 test.rs \
    --target "$(rustc --print host-tuple)" \
    --deny semicolon_in_expressions_from_non_local_macros
