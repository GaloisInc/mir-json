#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../common.sh"

# We check both `saw-rustc` and `crux-rustc` here, as each tool invokes
# different code paths related to function `Instance` resolution.

expect_no_panic \
  saw-rustc --edition=2018 test.rs \
    --target "$(rustc --print host-tuple)"

expect_no_panic \
  crux-rustc --edition=2018 test.rs --crate-type=lib \
    --target "$(rustc --print host-tuple)"
