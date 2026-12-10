pub trait Foo {
    type Assoc;
}

impl Foo for u8 {
    type Assoc = u8;
}


pub trait Bar {
    fn bar() {}
}

impl<T: Foo> Bar for Result<T, T::Assoc> {
}


pub fn run() {
    <Result<u8, u8> as Bar>::bar();
}
