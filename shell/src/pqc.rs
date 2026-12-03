//! ML-KEM-768 primitive boundary for the extracted TLS core.

use libcrux_ml_kem::mlkem768::{portable, MlKem768PublicKey};

use crate::core::{Lib_Memzero0_memzero0, Secret};

#[cfg(kani)]
#[path = "../verify/pqc_abi.rs"]
mod verification;

/// Validate the peer's serialized encapsulation key and encapsulate using the
/// independent 32-byte random input supplied by the TLS caller.
///
/// # Safety
/// The input pointers must be readable. The two output pointers must be
/// writable and disjoint from each other and both inputs. The pointed-to
/// arrays must be live for the entire call.
#[no_mangle]
pub unsafe extern "C" fn Rust_MlKem768_encapsulate(
    key: *const [u8; 1184],
    randomness: *const [u8; 32],
    ciphertext: *mut [u8; 1088],
    shared_secret: *mut [u8; 32],
) -> bool {
    let key = MlKem768PublicKey::from(unsafe { &*key });
    if !portable::validate_public_key(&key) {
        return false;
    }

    let (encapsulation, secret) = portable::encapsulate(&key, unsafe { *randomness });
    let secret = Secret(secret);
    unsafe {
        *ciphertext = *encapsulation.as_slice();
        *shared_secret = secret.0;
    }
    true
}

/// # Safety
/// `shared_secret` must point to a live writable 64-byte array.
#[no_mangle]
pub unsafe extern "C" fn Rust_MlKem768_wipe_shared(shared_secret: *mut [u8; 64]) {
    unsafe { Lib_Memzero0_memzero0(shared_secret.cast(), 64) };
}
