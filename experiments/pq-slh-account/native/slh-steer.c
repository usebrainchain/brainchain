// Searches one SLH-DSA-SHA2-192s hypertree layer message for an exact WOTS+ step count.
//
// The verifier derives each layer's 24-byte message from a hash whose input the signature controls:
// the root of FORS tree 16 for layer 0, and the top XMSS authentication sibling of the layer below
// for layers 1 to 6. This tool varies bytes 16..23 of that sibling as a big-endian counter from 0
// upward and prints the smallest counter whose message walks exactly <target> chain steps.
// It is a search helper for hostile test inputs only. The caller recomputes every result with the
// reference model, so a wrong answer here can waste time but cannot change a reported figure.
//
//   slh-steer <threads> <target> <hprefix> <adrs> <node> <sibling> <nodeLeft> [<tprefix>]
//   slh-steer --eval <counter> <hprefix> <adrs> <node> <sibling> <nodeLeft> [<tprefix>]
//
// hprefix: PK.seed || 104 zero bytes (128 bytes). adrs: the 22-byte compressed address of the hash.
// message = SHA-512(hprefix || adrs || left || right)[0..24], with (left, right) = (node, sibling)
// when nodeLeft is 1. With tprefix (FORS root: hprefix || T address || 16 FORS roots), the layer
// message is SHA-512(tprefix || message)[0..24] instead.
#include <openssl/sha.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

#define CHUNK_BITS 20

static uint8_t hprefix[128], block1[128], block2[128];
static SHA512_CTX hstate, tstate;
static int counter_at, use_t, tail_len;
static uint32_t target;
static _Atomic uint64_t next_chunk, best = UINT64_MAX, done_attempts;

static int unhex(const char *hex, uint8_t *out, size_t max) {
  size_t n = strlen(hex);
  if (n >= 2 && hex[0] == '0' && (hex[1] == 'x' || hex[1] == 'X')) { hex += 2; n -= 2; }
  if (n % 2 || n / 2 > max) return -1;
  for (size_t i = 0; i < n / 2; i++) {
    unsigned v;
    if (sscanf(hex + 2 * i, "%2x", &v) != 1) return -1;
    out[i] = (uint8_t)v;
  }
  return (int)(n / 2);
}

static void put_length(uint8_t *block, uint64_t bytes) {
  memset(block + 112, 0, 16);
  uint64_t bits = bytes * 8;
  for (int i = 0; i < 8; i++) block[127 - i] = (uint8_t)(bits >> (8 * i));
}

static inline uint32_t steps_of(uint64_t a, uint64_t b, uint64_t c) {
  const uint64_t m = 0x0f0f0f0f0f0f0f0fULL;
  uint64_t s = ((a & m) + ((a >> 4) & m)) * 0x0101010101010101ULL >> 56;
  s += ((b & m) + ((b >> 4) & m)) * 0x0101010101010101ULL >> 56;
  s += ((c & m) + ((c >> 4) & m)) * 0x0101010101010101ULL >> 56;
  uint32_t checksum = 720 - (uint32_t)s;
  return checksum + 45 - (checksum >> 8) - ((checksum >> 4) & 15) - (checksum & 15);
}

static inline void message(uint64_t counter, uint8_t *b1, uint8_t *b2, uint64_t out[3]) {
  for (int i = 0; i < 8; i++) b1[counter_at + i] = (uint8_t)(counter >> (56 - 8 * i));
  SHA512_CTX c = hstate;
  SHA512_Transform(&c, b1);
  if (use_t) {
    for (int w = 0; w < 3; w++)
      for (int i = 0; i < 8; i++) b2[tail_len + 8 * w + i] = (uint8_t)(c.h[w] >> (56 - 8 * i));
    SHA512_CTX t = tstate;
    SHA512_Transform(&t, b2);
    out[0] = t.h[0]; out[1] = t.h[1]; out[2] = t.h[2];
  } else {
    out[0] = c.h[0]; out[1] = c.h[1]; out[2] = c.h[2];
  }
}

static void *worker(void *unused) {
  (void)unused;
  uint8_t b1[128], b2[128];
  memcpy(b1, block1, 128);
  memcpy(b2, block2, 128);
  for (;;) {
    uint64_t chunk = atomic_fetch_add(&next_chunk, 1);
    uint64_t start = chunk << CHUNK_BITS;
    if (start >= atomic_load(&best)) return NULL;
    for (uint64_t i = 0; i < (1ULL << CHUNK_BITS); i++) {
      uint64_t m[3];
      message(start + i, b1, b2, m);
      if (steps_of(m[0], m[1], m[2]) == target) {
        uint64_t found = start + i, seen = atomic_load(&best);
        while (found < seen && !atomic_compare_exchange_weak(&best, &seen, found)) {}
        break;
      }
    }
    atomic_fetch_add(&done_attempts, 1ULL << CHUNK_BITS);
  }
}

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

static int usage(void) {
  fprintf(stderr, "usage: slh-steer <threads> <target> <hprefix> <adrs> <node> <sibling> <nodeLeft> [<tprefix>]\n"
                  "       slh-steer --eval <counter> <hprefix> <adrs> <node> <sibling> <nodeLeft> [<tprefix>]\n");
  return 2;
}

int main(int argc, char **argv) {
  if (argc != 8 && argc != 9) return usage();
  int eval = strcmp(argv[1], "--eval") == 0;
  uint8_t adrs[22], node[24], sibling[24], tprefix[1024];
  if (unhex(argv[3], hprefix, 128) != 128 || unhex(argv[4], adrs, 22) != 22 || unhex(argv[5], node, 24) != 24 ||
      unhex(argv[6], sibling, 24) != 24 || (strcmp(argv[7], "0") && strcmp(argv[7], "1"))) return usage();
  int node_left = argv[7][0] == '1';
  int tlen = 0;
  if (argc == 9) {
    tlen = unhex(argv[8], tprefix, sizeof tprefix);
    if (tlen < 128 || memcmp(tprefix, hprefix, 128) || tlen % 128 + 24 + 17 > 128) return usage();
    use_t = 1;
  }

  SHA512_Init(&hstate);
  SHA512_Transform(&hstate, hprefix);
  memset(block1, 0, 128);
  memcpy(block1, adrs, 22);
  memcpy(block1 + 22, node_left ? node : sibling, 24);
  memcpy(block1 + 46, node_left ? sibling : node, 24);
  block1[70] = 0x80;
  put_length(block1, 128 + 70);
  counter_at = (node_left ? 46 : 22) + 16;
  if (use_t) {
    SHA512_Init(&tstate);
    for (int i = 0; i + 128 <= tlen; i += 128) SHA512_Transform(&tstate, tprefix + i);
    tail_len = tlen % 128;
    memset(block2, 0, 128);
    memcpy(block2, tprefix + tlen - tail_len, tail_len);
    block2[tail_len + 24] = 0x80;
    put_length(block2, (uint64_t)tlen + 24);
  }

  if (eval) {
    uint64_t counter = strtoull(argv[2], NULL, 10), m[3];
    message(counter, block1, block2, m);
    printf("{\"counter\":\"%llu\",\"message\":\"0x%016llx%016llx%016llx\",\"steps\":%u}\n", (unsigned long long)counter,
           (unsigned long long)m[0], (unsigned long long)m[1], (unsigned long long)m[2], steps_of(m[0], m[1], m[2]));
    return 0;
  }

  int threads = atoi(argv[1]);
  target = (uint32_t)atoi(argv[2]);
  // A layer walks 45 + 15k steps, where k = 17a + b for the checksum's top digits a <= 2 and b <= 15
  // (b <= 13 when a = 2, since the checksum is at most 720). Other targets cannot occur.
  uint32_t k = (target - 45) / 15;
  if (threads < 1 || threads > 64 || target < 45 || target > 750 || (target - 45) % 15 || k == 16 || k == 33 || k > 47) return usage();
  setpriority(PRIO_PROCESS, 0, 19);
  pthread_t th[64];
  double t0 = now(), last = t0;
  for (int i = 0; i < threads; i++) pthread_create(&th[i], NULL, worker, NULL);
  // Report progress while the workers run; join once every chunk below the best hit is done.
  for (;;) {
    struct timespec pause = {1, 0};
    nanosleep(&pause, NULL);
    uint64_t chunk = atomic_load(&next_chunk);
    if (atomic_load(&best) != UINT64_MAX && (chunk << CHUNK_BITS) > atomic_load(&best)) break;
    if (now() - last >= 60) {
      last = now();
      double n = (double)atomic_load(&done_attempts);
      fprintf(stderr, "slh-steer: target %u, %.3g attempts, %.1f M/s\n", target, n, n / (last - t0) / 1e6);
    }
  }
  for (int i = 0; i < threads; i++) pthread_join(th[i], NULL);
  double seconds = now() - t0;
  uint64_t found = atomic_load(&best), m[3];
  message(found, block1, block2, m);
  printf("{\"counter\":\"%llu\",\"message\":\"0x%016llx%016llx%016llx\",\"steps\":%u,\"attempts\":%llu,\"seconds\":%.1f}\n",
         (unsigned long long)found, (unsigned long long)m[0], (unsigned long long)m[1], (unsigned long long)m[2],
         steps_of(m[0], m[1], m[2]), (unsigned long long)atomic_load(&done_attempts), seconds);
  return steps_of(m[0], m[1], m[2]) == target ? 0 : 1;
}
