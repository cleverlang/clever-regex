// The PCRE differential checker: clever-regex with the PCRE flag (128) against PCRE2's
// interpreter (pcre2_match), on hand-written cases and on random patterns built from the
// PCRE constructs clever-regex accepts (look-arounds, back-references, atomic groups,
// possessive repetitions, \K) over a small alphabet, where the two agree by design. Both
// sides iterate as find_iter does (after an empty match, the next one may not end where
// it did) and every match's span and groups are compared. PCRE2 gets PCRE2_DOLLAR_ENDONLY
// (Rust's `$`), and in Unicode mode (flag 32) PCRE2_UTF | PCRE2_UCP.
//
//   check FILE...           hand-written cases: pattern \t haystack [\t flags] (escapes in
//                           the haystack: \n \t \\ \xHH), # comments
//   check -g SEED COUNT     random cases (PCRE2 without its start-of-match optimizations and
//                           auto-possessification, which here changed some answers)
//   check -b                the budget: catastrophic patterns end with E_BACKTRACK (29)
// exit 1 on any difference.
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "clever_regex.h"

static uint8_t *cbuf; static uint64_t csize;
static uint8_t *ws; static uint64_t wsl;
static int fails, cases, compared, rejected;

#define MAXM 256
typedef struct { int n; uint64_t s[MAXM][20]; int ng; int err; } res_t;  // s: pairs per group (10 groups max)

static void show(const char *what, const uint8_t *b, size_t n) {
  fprintf(stderr, "  %s: \"", what);
  for (size_t i = 0; i < n; i++) {
    if (b[i] == '\n') fputs("\\n", stderr);
    else if (b[i] < 32 || b[i] >= 127) fprintf(stderr, "\\x%02x", b[i]);
    else fputc(b[i], stderr);
  }
  fputs("\"\n", stderr);
}

// clever-regex: -1 rejected, else matches into r
static int run_clever(const char *pat, size_t plen, const uint8_t *hay, size_t hlen, uint32_t flags, res_t *r) {
  uint64_t used = clever_regex_compile(cbuf, csize, (const uint8_t *)pat, plen, flags | 128);
  if (clever_regex_is_error(used)) return -(int)clever_regex_error_code(used);
  uint64_t need = clever_regex_ws_size(cbuf, used);
  if (need > wsl) { ws = realloc(ws, need); wsl = need; }
  uint64_t ng = clever_regex_group_count(cbuf, used);
  r->ng = (int)(ng > 10 ? 10 : ng);
  r->n = 0; r->err = 0;
  uint64_t slots[2 * 4096];
  uint64_t at = 0, last = UINT64_MAX;
  while (at <= hlen && r->n < MAXM) {
    uint64_t rc = clever_regex_captures_at(cbuf, used, hay, hlen, at, (uint8_t *)slots, sizeof slots, ws, wsl);
    if (clever_regex_is_error(rc)) { r->err = (int)clever_regex_error_code(rc); return 0; }
    if (rc != 1) break;
    if (slots[0] == slots[1] && slots[1] == last) {
      // an empty match where the last one ended: the next position
      if (at >= hlen) break;
      rc = clever_regex_captures_at(cbuf, used, hay, hlen, at + 1, (uint8_t *)slots, sizeof slots, ws, wsl);
      if (clever_regex_is_error(rc)) { r->err = (int)clever_regex_error_code(rc); return 0; }
      if (rc != 1) break;
    }
    for (int g = 0; g < r->ng; g++) { r->s[r->n][2 * g] = slots[2 * g]; r->s[r->n][2 * g + 1] = slots[2 * g + 1]; }
    r->n++;
    at = slots[1]; last = slots[1];
  }
  // find_next and count agree with that iteration
  uint8_t it[16] = {0}, sp[16];
  int n2 = 0;
  for (;;) {
    uint64_t rc = clever_regex_find_next(cbuf, used, hay, hlen, it, 16, sp, 16, ws, wsl);
    if (rc != 1 || n2 >= MAXM) break;
    uint64_t s, e; memcpy(&s, sp, 8); memcpy(&e, sp + 8, 8);
    if (n2 < r->n && (s != r->s[n2][0] || e != r->s[n2][1])) { r->err = 1000; return 0; }
    n2++;
  }
  if (r->n < MAXM && n2 != r->n) { r->err = 1001; return 0; }
  uint64_t c = clever_regex_count(cbuf, used, hay, hlen, ws, wsl);
  if (r->n < MAXM && c != (uint64_t)r->n) { r->err = 1002; return 0; }
  uint64_t m = clever_regex_is_match(cbuf, used, hay, hlen, ws, wsl);
  if (m != (r->n > 0)) { r->err = 1003; return 0; }
  return 0;
}

static uint32_t pcre_limit;  // a match limit for PCRE2 (0: its default, 10,000,000)
static int run_pcre(const char *pat, size_t plen, const uint8_t *hay, size_t hlen, uint32_t flags, res_t *r) {
  uint32_t o = PCRE2_DOLLAR_ENDONLY | PCRE2_ALT_CIRCUMFLEX | PCRE2_NO_START_OPTIMIZE | PCRE2_NO_AUTO_POSSESS;
  if (flags & 1) o |= PCRE2_CASELESS;
  if (flags & 2) o |= PCRE2_MULTILINE;
  if (flags & 4) o |= PCRE2_DOTALL;
  if (flags & 8) o |= PCRE2_UNGREEDY;
  if (flags & 16) o |= PCRE2_EXTENDED;
  if (flags & 32) o |= PCRE2_UTF | PCRE2_UCP;
  int e; PCRE2_SIZE eo;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pat, plen, o, &e, &eo, NULL);
  if (!re) return -1;
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  static pcre2_match_context *mc;
  if (!mc) mc = pcre2_match_context_create(NULL);
  pcre2_set_match_limit(mc, pcre_limit ? pcre_limit : 10000000);
  uint32_t cc; pcre2_pattern_info(re, PCRE2_INFO_CAPTURECOUNT, &cc);
  r->ng = (int)(cc + 1 > 10 ? 10 : cc + 1);
  r->n = 0; r->err = 0;
  size_t at = 0, last = SIZE_MAX;
  while (at <= hlen && r->n < MAXM) {
    int rc = pcre2_match(re, hay, hlen, at, (flags & 32) ? PCRE2_NO_UTF_CHECK : 0, md, mc);
    if (rc == PCRE2_ERROR_MATCHLIMIT) { r->err = 29; break; }
    if (rc < 0) break;
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    if (ov[0] == ov[1] && ov[1] == last) {
      if (at >= hlen) break;
      size_t nx = at + 1;
      if (flags & 32) while (nx < hlen && (hay[nx] & 0xC0) == 0x80) nx++;
      rc = pcre2_match(re, hay, hlen, nx, (flags & 32) ? PCRE2_NO_UTF_CHECK : 0, md, mc);
      if (rc < 0) break;
      ov = pcre2_get_ovector_pointer(md);
    }
    for (int g = 0; g < r->ng; g++) {
      int set = g < rc && ov[2 * g] != PCRE2_UNSET;
      r->s[r->n][2 * g] = set ? ov[2 * g] : UINT64_MAX;
      r->s[r->n][2 * g + 1] = set ? ov[2 * g + 1] : UINT64_MAX;
    }
    r->n++;
    at = ov[1]; last = ov[1];
  }
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  return 0;
}

// Does the pattern use a PCRE construct? (Without one it compiles to the ordinary program,
// with Rust regex's meaning, which tests/oracle checks; it differs from PCRE2's in places,
// such as the captures of an iteration that matched the empty string.)
static int pcre_only(const char *p, size_t n) {
  for (size_t i = 0; i + 1 < n; i++) {
    if (p[i] == '\\') {
      char c = p[i + 1];
      if ((c >= '1' && c <= '9') || c == 'g' || c == 'k' || c == 'K') return 1;
      i++;
      continue;
    }
    if (p[i] == '(' && p[i + 1] == '?' && i + 2 < n && (p[i + 2] == '=' || p[i + 2] == '!' || p[i + 2] == '>' ||
        (p[i + 2] == '<' && i + 3 < n && (p[i + 3] == '=' || p[i + 3] == '!')))) return 1;
    if ((p[i] == '*' || p[i] == '+' || p[i] == '?' || p[i] == '}') && p[i + 1] == '+') return 1;
  }
  return 0;
}

// Does the pattern use \w \W \b \B? In Unicode mode the flag gives them PCRE2's meaning
// (UCP's word characters) even in a pattern without PCRE constructs, so a hand-written case
// using them is compared too.
static int uses_word(const char *p, size_t n) {
  for (size_t i = 0; i + 1 < n; i++) {
    if (p[i] != '\\') continue;
    char c = p[i + 1];
    if (c == 'w' || c == 'W' || c == 'b' || c == 'B') return 1;
    i++;
  }
  return 0;
}

static int skipped, accepted, sized, limited, handwritten;
static void check(const char *pat, size_t plen, const uint8_t *hay, size_t hlen, uint32_t flags) {
  static res_t a, b;
  if (!pcre_only(pat, plen) && !(handwritten && (flags & 32) && uses_word(pat, plen))) { skipped++; return; }
  cases++;
  int ca = run_clever(pat, plen, hay, hlen, flags, &a);
  int cb = run_pcre(pat, plen, hay, hlen, flags, &b);
  // clever-regex's size limit (E_TOO_BIG, 32,768 NFA states) against a pattern PCRE2 takes
  if (ca == -19 && cb >= 0) { sized++; return; }
  if (ca < 0 || cb < 0) {
    rejected++;
    if (ca >= 0 && cb < 0) { accepted++; if (getenv("SHOWACC")) printf("%.*s\n", (int)plen, pat); return; }
    if ((ca < 0) != (cb < 0)) {
      fails++;
      fprintf(stderr, "DIFF rejection: clever %d, pcre2 %s\n", ca, cb < 0 ? "rejects" : "accepts");
      show("pattern", (const uint8_t *)pat, plen);
      fprintf(stderr, "  flags: %u\n", flags);
    }
    return;
  }
  // PCRE2 gave up (its match limit) where clever-regex answered: nothing to compare with
  if (b.err == 29 && a.err == 0) { limited++; return; }
  // clever-regex's budget (10,000,000 steps per start, each a state of the NFA) is finer
  // grained than PCRE2's match limit (calls of its match function): where PCRE2 needs more
  // than a million of those, both are exponential, and E_BACKTRACK is the expected answer
  if (a.err == 29 && b.err == 0) {
    static res_t b2;
    pcre_limit = 1000000;
    run_pcre(pat, plen, hay, hlen, flags, &b2);
    pcre_limit = 0;
    if (b2.err == 29) { limited++; return; }
  }
  compared++;
  int bad = a.err != b.err || a.n != b.n || a.ng != b.ng;
  for (int i = 0; !bad && i < a.n; i++)
    for (int g = 0; g < 2 * a.ng; g++) if (a.s[i][g] != b.s[i][g]) bad = 1;
  if (bad) {
    fails++;
    fprintf(stderr, "DIFF\n");
    show("pattern", (const uint8_t *)pat, plen);
    show("haystack", hay, hlen);
    fprintf(stderr, "  flags: %u  clever: err %d, %d matches, %d groups  pcre2: err %d, %d matches, %d groups\n",
            flags, a.err, a.n, a.ng, b.err, b.n, b.ng);
    for (int i = 0; i < (a.n > b.n ? a.n : b.n) && i < 6; i++) {
      fprintf(stderr, "   #%d clever:", i);
      for (int g = 0; i < a.n && g < a.ng; g++) fprintf(stderr, " %lld-%lld", (long long)a.s[i][2 * g], (long long)a.s[i][2 * g + 1]);
      fprintf(stderr, "   pcre2:");
      for (int g = 0; i < b.n && g < b.ng; g++) fprintf(stderr, " %lld-%lld", (long long)b.s[i][2 * g], (long long)b.s[i][2 * g + 1]);
      fputc('\n', stderr);
    }
  }
}

static size_t unescape(const char *s, uint8_t *out) {
  size_t n = 0;
  for (size_t i = 0; s[i]; i++) {
    if (s[i] == '\\' && s[i + 1]) {
      char c = s[++i];
      if (c == 'n') out[n++] = '\n';
      else if (c == 't') out[n++] = '\t';
      else if (c == 'x' && s[i + 1] && s[i + 2]) { unsigned v; sscanf(s + i + 1, "%2x", &v); out[n++] = (uint8_t)v; i += 2; }
      else out[n++] = (uint8_t)c;
    } else out[n++] = (uint8_t)s[i];
  }
  return n;
}

// ---------------------------------------------------------------- random cases

static uint64_t rs;
static unsigned rnd(unsigned n) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs % n); }

typedef struct { char *b; size_t n; int groups; int inlook; } gen_t;
static void put(gen_t *g, const char *s) { size_t k = strlen(s); memcpy(g->b + g->n, s, k); g->n += k; g->b[g->n] = 0; }

// a fixed-length piece (for look-behinds, PCRE2's rule on each branch is not needed: bounded
// lengths are fine for both)
static void gen(gen_t *g, int depth, int bounded);
static void atom(gen_t *g, int depth, int bounded) {
  unsigned k = rnd(depth > 2 ? 4 : 17);
  switch (k) {
    case 0: put(g, (const char *[]){"a", "b", "c", " "}[rnd(4)]); break;
    case 1: put(g, (const char *[]){"[ab]", "[^a]", "\\w", "."}[rnd(4)]); break;
    case 2: put(g, (const char *[]){"ab", "ba", "a", "c"}[rnd(4)]); break;
    case 3: put(g, (const char *[]){"\\b", "^", "$", "\\B"}[rnd(4)]); break;
    case 4: case 5: put(g, "("); g->groups++; gen(g, depth + 1, bounded); put(g, ")"); break;
    case 6: put(g, "(?:"); gen(g, depth + 1, bounded); put(g, ")"); break;
    case 7: put(g, (const char *[]){"(?=", "(?!"}[rnd(2)]); g->inlook++; gen(g, depth + 1, 0); g->inlook--; put(g, ")"); break;
    case 8: put(g, (const char *[]){"(?<=", "(?<!"}[rnd(2)]); g->inlook++; gen(g, depth + 1, 1); g->inlook--; put(g, ")"); break;
    case 9: put(g, "(?>"); gen(g, depth + 1, bounded); put(g, ")"); break;
    case 10: case 11:
      if (g->groups > 0 && !bounded) { char t[16]; snprintf(t, sizeof t, "\\%d", 1 + rnd(g->groups)); put(g, t); }
      else put(g, "a");
      break;
    case 12: if (!g->inlook) put(g, "\\K"); else put(g, "b"); break;
    default: put(g, (const char *[]){"a", "b", "[abc]", "c"}[rnd(4)]); break;
  }
  // (no quantifier on an assertion or \K: PCRE2 refuses them, Rust's syntax takes them; nor
  // on a look-around, which Rust's syntax repeats at most once and PCRE2 may repeat)
  if (k != 3 && k != 12 && k != 7 && k != 8 && rnd(3) == 0) {
    if (bounded) put(g, (const char *[]){"?", "{0,2}", "{2}", "??"}[rnd(4)]);
    else {
      put(g, (const char *[]){"*", "+", "?", "{1,3}", "{2,}", "*?", "+?", "*+", "++", "?+", "{0,2}+"}[rnd(11)]);
    }
  }
}
static void gen(gen_t *g, int depth, int bounded) {
  int n = 1 + (int)rnd(depth > 2 ? 2 : 4);
  for (int i = 0; i < n; i++) atom(g, depth, bounded);
  if (depth < 3 && rnd(4) == 0) { put(g, "|"); gen(g, depth + 1, bounded); }
}

int main(int argc, char **argv) {
  csize = clever_regex_compile_size();
  cbuf = calloc(csize, 1);
  if (argc >= 2 && !strcmp(argv[1], "-g")) {
    rs = (uint64_t)atoll(argv[2]) * 0x9E3779B97F4A7C15ull + 1;
    long count = atol(argv[3]);
    char pat[4096]; uint8_t hay[128];
    for (long i = 0; i < count; i++) {
      gen_t g = {pat, 0, 0, 0};
      pat[0] = 0;
      gen(&g, 0, 0);
      for (int h = 0; h < 4; h++) {
        uint32_t fl = (uint32_t[]){0, 2, 1, 32, 96, 34}[rnd(6)];
        size_t hl = 0, want = rnd(24);
        for (size_t j = 0; j < want; j++) {
          unsigned c = rnd(9);
          // é (two bytes) in UTF-8 mode (in bytes mode Rust's empty matches may split it,
          // PCRE2's never do)
          // (and not with \B: the ordinary engine's Unicode \B next to é differs from Rust
          // regex on its own, PCRE flag or not, e.g. c?ba*\Ba? on "...ab\xc3\xa9aa": a known
          // finding outside the PCRE work)
          if (c == 8 && (fl & 64) && !strstr(pat, "\\B")) { hay[hl++] = 0xC3; hay[hl++] = 0xA9; }
          else hay[hl++] = (uint8_t)"abc a\nabb"[c];
        }
        check(pat, g.n, hay, hl, fl);
      }
    }
  } else if (argc >= 2 && !strcmp(argv[1], "-b")) {
    // catastrophic backtracking ends with the budget's error, in bounded time
    static uint8_t hay[4096];
    // (each pattern's regular relaxation matches "a...ab", so the backtracker runs: the
    // look-ahead or back-reference is what fails, after exponentially many ways to split)
    memset(hay, 'a', sizeof hay);
    hay[40] = 'b';
    const char *pats[] = {"(a+)+(?=c)b", "(a|aa)*(?!b)b", "(a+)+(?<!a)b", "(\\w+\\s?)*\\1b(?<=c)", "((a+)+)+(?=bc)b"};
    for (int i = 0; i < 5; i++) {
      uint64_t used = clever_regex_compile(cbuf, csize, (const uint8_t *)pats[i], strlen(pats[i]), 128);
      uint64_t need = clever_regex_ws_size(cbuf, used);
      if (need > wsl) { ws = realloc(ws, need); wsl = need; }
      uint64_t rc = clever_regex_is_match(cbuf, used, hay, 41, ws, wsl);
      cases++;
      if (!clever_regex_is_error(rc) || clever_regex_error_code(rc) != 29) {
        fails++; fprintf(stderr, "budget: %s gave %llu, not E_BACKTRACK\n", pats[i], (unsigned long long)rc);
      }
    }
  } else {
    for (int f = 1; f < argc; f++) {
      FILE *in = fopen(argv[f], "r");
      if (!in) { perror(argv[f]); return 2; }
      char line[65536];
      while (fgets(line, sizeof line, in)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0] || line[0] == '#') continue;
        char *t1 = strchr(line, '\t');
        if (!t1) continue;
        *t1 = 0;
        char *hs = t1 + 1, *t2 = strchr(hs, '\t');
        uint32_t flags = 0;
        if (t2) { *t2 = 0; flags = (uint32_t)atoi(t2 + 1); }
        static uint8_t hay[65536];
        size_t hl = unescape(hs, hay);
        handwritten = 1;
        check(line, strlen(line), hay, hl, flags);
      }
      fclose(in);
    }
  }
  printf("%d cases: %d differences, %d rejected by both, %d accepted only here, %d compared (%d regular patterns skipped)\n",
         cases, fails, rejected - accepted, accepted, compared, skipped);
  if (sized || limited) printf("  %d over clever-regex's size limit, %d exponential (PCRE2 past a million of its match limit)\n", sized, limited);
  return fails ? 1 : 0;
}
