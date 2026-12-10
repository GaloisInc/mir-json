A regression test for [issue
#345](https://github.com/GaloisInc/mir-json/issues/345). This ensures that
`mir-json` can properly monomorphize a call to a trait method that arises from
a specific type of impl that (1) mentions an associated type in the impl's head
and (2) omits an implementation of the method in the impl itself, instead
falling back on the trait's default implementation. See `Note [Normalizing
Instances for trait default implementations]` in `src/analyz/ty_json.rs` for
more discussion on why this is tricky.
