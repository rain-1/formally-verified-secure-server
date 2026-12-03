use super::*;
use libcrux_ml_kem::mlkem768::MlKem768Ciphertext;

#[derive(Clone, Copy)]
struct Encapsulation {
    key: [u8; 1184],
    key_index: usize,
    randomness: [u8; 32],
    randomness_index: usize,
    valid: bool,
    ciphertext: [u8; 1088],
    secret: [u8; 32],
}

// Kani runs each harness in isolation. Stubs model the primitive's return
// values and check the adapter supplies the exact expected inputs.
static mut EXPECTED: Option<Encapsulation> = None;
static mut STEP: u8 = 0;
static mut WIPE_LEN: u64 = 0;
static mut WIPES: u8 = 0;

fn model_validate(key: &MlKem768PublicKey) -> bool {
    let expected = unsafe { EXPECTED.unwrap() };
    assert_eq!(unsafe { STEP }, 0);
    assert_eq!(
        key.as_slice()[expected.key_index],
        expected.key[expected.key_index]
    );
    unsafe { STEP = 1 };
    expected.valid
}

fn model_encapsulate(
    key: &MlKem768PublicKey,
    randomness: [u8; 32],
) -> (MlKem768Ciphertext, [u8; 32]) {
    let expected = unsafe { EXPECTED.unwrap() };
    assert_eq!(unsafe { STEP }, 1);
    assert!(expected.valid);
    assert_eq!(
        key.as_slice()[expected.key_index],
        expected.key[expected.key_index]
    );
    assert_eq!(
        randomness[expected.randomness_index],
        expected.randomness[expected.randomness_index]
    );
    unsafe { STEP = 2 };
    (
        MlKem768Ciphertext::from(expected.ciphertext),
        expected.secret,
    )
}

unsafe extern "C" fn model_wipe(dst: *mut u8, len: u64) {
    assert_eq!(len, unsafe { WIPE_LEN });
    assert_eq!(unsafe { WIPES }, 0);
    unsafe {
        WIPES = 1;
        dst.write_bytes(0, len as usize);
    }
}

#[repr(C)]
struct Guarded<const N: usize> {
    before: u8,
    bytes: [u8; N],
    after: u8,
}

impl<const N: usize> Guarded<N> {
    fn new(bytes: [u8; N]) -> Self {
        Self {
            before: 0x5a,
            bytes,
            after: 0xa5,
        }
    }

    fn check_guards(&self) {
        assert_eq!(self.before, 0x5a);
        assert_eq!(self.after, 0xa5);
    }
}

#[kani::proof]
#[kani::stub(portable::validate_public_key, model_validate)]
#[kani::stub(portable::encapsulate, model_encapsulate)]
#[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
fn encapsulation_respects_the_primitive_contract() {
    let key = kani::any();
    let randomness = kani::any();
    let expected = Encapsulation {
        key,
        key_index: kani::any_where(|&index| index < 1184),
        randomness,
        randomness_index: kani::any_where(|&index| index < 32),
        valid: kani::any(),
        ciphertext: kani::any(),
        secret: kani::any(),
    };
    let old_ciphertext = kani::any();
    let old_secret = kani::any();
    let mut ciphertext = Guarded::new(old_ciphertext);
    let mut secret = Guarded::new(old_secret);
    // Universally chosen byte indices keep equality checks independent of
    // the sizes of the arrays. Every input and output byte is symbolic.
    let ciphertext_index: usize = kani::any_where(|&index| index < 1088);
    let secret_index: usize = kani::any_where(|&index| index < 32);
    unsafe {
        EXPECTED = Some(expected);
        WIPE_LEN = 32;
    }
    let ok = unsafe {
        Rust_MlKem768_encapsulate(&key, &randomness, &mut ciphertext.bytes, &mut secret.bytes)
    };
    assert_eq!(ok, expected.valid);
    assert_eq!(key[expected.key_index], expected.key[expected.key_index]);
    assert_eq!(
        randomness[expected.randomness_index],
        expected.randomness[expected.randomness_index]
    );
    if ok {
        assert_eq!(unsafe { STEP }, 2);
        assert_eq!(unsafe { WIPES }, 1);
        assert_eq!(
            ciphertext.bytes[ciphertext_index],
            expected.ciphertext[ciphertext_index]
        );
        assert_eq!(secret.bytes[secret_index], expected.secret[secret_index]);
    } else {
        assert_eq!(unsafe { STEP }, 1);
        assert_eq!(unsafe { WIPES }, 0);
        assert_eq!(
            ciphertext.bytes[ciphertext_index],
            old_ciphertext[ciphertext_index]
        );
        assert_eq!(secret.bytes[secret_index], old_secret[secret_index]);
    }
    ciphertext.check_guards();
    secret.check_guards();
}

#[kani::proof]
#[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
fn wipe_clears_exactly_the_combined_secret() {
    let mut shared = Guarded::new(kani::any());
    unsafe {
        WIPE_LEN = 64;
        Rust_MlKem768_wipe_shared(&mut shared.bytes);
    }
    assert_eq!(unsafe { WIPES }, 1);
    assert!(shared.bytes == [0; 64]);
    shared.check_guards();
}
