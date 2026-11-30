#include <stdbool.h>
#include <stdint.h>

#include "EverCrypt_AEAD.h"
#include "EverCrypt_AutoConfig2.h"
#include "internal/Vale.h"

extern bool nondet_bool(void);
extern uint32_t nondet_uint32(void);

static bool aesni;
static bool pclmulqdq;
static bool sse;
static bool avx;
static bool movbe;
static bool expected;

bool EverCrypt_AutoConfig2_has_aesni(void) { return aesni; }
bool EverCrypt_AutoConfig2_has_pclmulqdq(void) { return pclmulqdq; }
bool EverCrypt_AutoConfig2_has_sse(void) { return sse; }
bool EverCrypt_AutoConfig2_has_avx(void) { return avx; }
bool EverCrypt_AutoConfig2_has_movbe(void) { return movbe; }

/* Observe the dispatch before any cryptographic computation. */
uint64_t aes128_key_expansion(uint8_t *key, uint8_t *expanded) {
    (void)key;
    (void)expanded;
    __CPROVER_assert(expected, "AES key expansion requires Vale and all five features");
    __CPROVER_assume(false);
    return 0;
}

int main(void) {
    aesni = nondet_bool();
    pclmulqdq = nondet_bool();
    sse = nondet_bool();
    avx = nondet_bool();
    movbe = nondet_bool();
    expected = HACL_CAN_COMPILE_VALE && aesni && pclmulqdq && sse && avx && movbe;

    uint32_t iv_len = nondet_uint32();
    uint32_t ad_len = nondet_uint32();
    uint32_t length = nondet_uint32();
    uint8_t key[16], iv[12], ad[5], input[1], output[1], tag[16];
    EverCrypt_Error_error_code result;
    if (nondet_bool()) {
        result = EverCrypt_AEAD_encrypt_expand_aes128_gcm(
            key, iv, iv_len, ad, ad_len, input, length, output, tag);
    } else {
        result = EverCrypt_AEAD_decrypt_expand_aes128_gcm(
            key, iv, iv_len, ad, ad_len, input, length, tag, output);
    }
    __CPROVER_assert(!expected, "an available backend reaches the AES key expansion");
    __CPROVER_assert(result == EverCrypt_Error_UnsupportedAlgorithm,
                     "an unavailable backend returns unsupported");
    return 0;
}
