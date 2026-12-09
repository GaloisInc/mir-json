extern crate crucible;
use crucible::*;

fn f(b: bool) {
    match b {
        true => crucible_assume!(true),
        false => crucible_assume!(false),
    }
    match b {
        true => crucible_assert!(true),
        false => crucible_assert!(false),
    }
}

#[crux::test]
pub fn crux_test() {
    f(true);
}
