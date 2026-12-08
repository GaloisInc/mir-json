A regression test for [issue
#344](https://github.com/GaloisInc/mir-json/issues/344). This ensures that
various macros defined in the `crucible` crate do not trigger
`semicolon_in_expressions_from_non_local_macros` warnings.
