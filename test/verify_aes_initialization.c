#include <stdbool.h>
#include <stdint.h>

#include "EverCrypt_AutoConfig2.h"
#include "internal/Vale.h"

extern uint64_t nondet_uint64(void);

static uint64_t aes_and_clmul;
static uint64_t avx;
static uint64_t osxsave;
static uint64_t avx_xcr0;
static uint64_t sse;
static uint64_t movbe;

uint64_t check_aesni(void) { return aes_and_clmul; }
uint64_t check_avx(void) { return avx; }
uint64_t check_osxsave(void) { return osxsave; }
uint64_t check_avx_xcr0(void) {
    __CPROVER_assert(osxsave != 0, "XGETBV is guarded by OSXSAVE");
    return avx_xcr0;
}
uint64_t check_sse(void) { return sse; }
uint64_t check_movbe(void) { return movbe; }

uint64_t check_sha(void) { return nondet_uint64(); }
uint64_t check_adx_bmi2(void) { return nondet_uint64(); }
uint64_t check_avx2(void) { return nondet_uint64(); }
uint64_t check_rdrand(void) { return nondet_uint64(); }
uint64_t check_avx512(void) { return nondet_uint64(); }
uint64_t check_avx512_xcr0(void) {
    __CPROVER_assert(osxsave != 0, "AVX-512 XGETBV is guarded by OSXSAVE");
    return nondet_uint64();
}

static void check_flags(bool aes, bool avx_ready, bool sse_ready, bool movbe_ready) {
    __CPROVER_assert(EverCrypt_AutoConfig2_has_aesni() == aes, "AES-NI flag matches the combined probe");
    __CPROVER_assert(EverCrypt_AutoConfig2_has_pclmulqdq() == aes, "PCLMULQDQ flag matches the combined probe");
    __CPROVER_assert(EverCrypt_AutoConfig2_has_avx() == avx_ready, "AVX requires the CPU and OS probes");
    __CPROVER_assert(EverCrypt_AutoConfig2_has_sse() == sse_ready, "SSE flag matches the probe");
    __CPROVER_assert(EverCrypt_AutoConfig2_has_movbe() == movbe_ready, "MOVBE flag matches the probe");
}

int main(void) {
    check_flags(false, false, false, false);
    aes_and_clmul = nondet_uint64();
    avx = nondet_uint64();
    osxsave = nondet_uint64();
    avx_xcr0 = nondet_uint64();
    sse = nondet_uint64();
    movbe = nondet_uint64();
    EverCrypt_AutoConfig2_init();

    bool aes = HACL_CAN_COMPILE_VALE && aes_and_clmul != 0;
    bool avx_ready = HACL_CAN_COMPILE_VALE && avx != 0 && osxsave != 0 && avx_xcr0 != 0;
    bool sse_ready = HACL_CAN_COMPILE_VALE && sse != 0;
    bool movbe_ready = HACL_CAN_COMPILE_VALE && movbe != 0;
    check_flags(aes, avx_ready, sse_ready, movbe_ready);
    return 0;
}
