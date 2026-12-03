#!/usr/bin/env python3
"""Standalone verifier for the note "Multiplicative complexity of matrix
multiplication over F_2 exceeds 2n^2" (PROOF.md).

Written from PROOF.md alone.  Standard library only; exact arithmetic
(integers and fractions).  Exit code 0 iff every check passes.

Two kinds of checks:
  CERT    numerical certificates the proofs depend on (Theorems 1, 2, 3,
          and the numeric facts of Lemma 7.1 / Proposition 11.1).
  SANITY  small-instance brute-force checks of elementary lemmas.  These
          are sanity checks, NOT proofs: the general statements rest on
          the written proofs.

Usage:  python3 verify.py [--deep] [--procs P]
  default : all certificates (including the full Theorem 1 certificate)
            and the sanity checks, with the 3x3 floor-chain check on all
            subspaces of dimension <= 2 or >= 7 plus a random sample of
            the others.
  --deep  : additionally runs the floor-chain construction on ALL
            8,283,458 subspaces of F_2^{3x3}.
"""

import sys
import time
import random
import itertools
from fractions import Fraction as Fr
from math import comb
from multiprocessing import Pool

RESULTS = []


def report(kind, name, ok, detail, t0):
    dt = time.time() - t0
    tag = "PASS" if ok else "FAIL"
    line = "[%s] %-6s %s: %s (%.1fs)" % (tag, kind, name, detail, dt)
    print(line, flush=True)
    RESULTS.append(ok)


def cdiv(a, b):
    """ceil(a/b) for integers, b > 0."""
    return -((-a) // b)


# ---------------------------------------------------------------------------
# Numeric facts on lambda = log2(4/3)
# ---------------------------------------------------------------------------

def check_lambda_facts():
    t0 = time.time()
    p3 = 3 ** 100000
    a = p3 > 2 ** 158496          # => lambda' = 41504/100000 >= lambda
    b = p3 < 2 ** 158497          # => lambda > 41503/100000 (Prop 11.1)
    c = 2 ** 19 < 3 ** 12         # => lambda < 5/12 (Theorem 2)
    # lambda = log2(4/3) = 2 - log2 3.  lambda <= 41504/1e5 <=> log2 3 >= 158496/1e5
    ok = a and b and c
    report("CERT", "lambda bounds", ok,
           "3^100000 > 2^158496: %s; 3^100000 < 2^158497: %s; 2^19 < 3^12: %s"
           % (a, b, c), t0)


def check_prop_11_1_numbers():
    t0 = time.time()
    lam_lo = Fr(41503, 100000)
    C_up = Fr(1, 4) + Fr(3, 4) / lam_lo           # C < this since lambda > lam_lo
    # lambda > lam_lo strictly, so C < C_up strictly; 1 - 2/C is increasing in C,
    # hence 1 - 2/C < 1 - 2/C_up.
    ok1 = C_up <= Fr(341503, 166012)
    ok1s = C_up == Fr(341503, 166012)
    bound = 1 - 2 / C_up
    ok2 = bound <= Fr(9479, 341503)
    ok3 = 9479 * 36 == 341244 and 341244 < 341503
    # 3/8 < lambda < 3/4 used in case g = tau
    ok4 = Fr(3, 8) < lam_lo and Fr(41504, 100000) < Fr(3, 4)
    # 3/(4 lambda) < 2 <=> lambda > 3/8
    ok = ok1 and ok2 and ok3 and ok4
    report("CERT", "Prop 11.1 numbers", ok,
           "C < 1/4+3/(4*41503/1e5) = 341503/166012 (exact equality: %s); 1-2/C < 1-2*166012/341503 = %s <= 9479/341503: %s; "
           "9479*36=341244<341503: %s; 3/8<lambda<3/4: %s"
           % (ok1s, bound, ok2, ok3, ok4), t0)


def check_lemma_7_1_numbers():
    t0 = time.time()
    ok_base = 64 * 15 ** 2 <= 2 ** 14 and 64 * 15 ** 2 == 14400
    # ((n+2)/(n+1))^2 < 2 for n >= 14  <=> (n+2)^2 < 2(n+1)^2
    ok_ratio = all((n + 2) ** 2 < 2 * (n + 1) ** 2 for n in range(14, 2000))
    # closed form: 2(n+1)^2 - (n+2)^2 = n^2 - 2 > 0 for n >= 2
    ok_direct = all(64 * (n + 1) ** 2 <= 2 ** n for n in range(14, 3000))
    ok = ok_base and ok_ratio and ok_direct
    report("CERT", "Lemma 7.1 64(n+1)^2 <= 2^n (n>=14)", ok,
           "n=14: 14400 <= 16384; ratio step (n+2)^2 < 2(n+1)^2 <=> n^2 > 2; "
           "direct check n=14..2999", t0)


# ---------------------------------------------------------------------------
# Theorem 2: closed-form inequality
# ---------------------------------------------------------------------------

def thm2_exact_n(n, all_q):
    """Return None if every step of Section 10 holds for this n, else a message."""
    N = n * n
    Delta = n // 100
    r = Delta + 1
    B = 2 * N + Delta
    Q = n // 4
    qs = range(0, Q + 1) if all_q else [Q]
    if not (1 <= r <= n - 1):
        return "r out of range"
    for q in qs:
        s0 = n - q - r - 1
        if s0 < 2:
            return "s0(%d)<2" % q
        if n - q - 2 < 0:
            return "n-q-2<0 at q=%d" % q
        if min(n - r - 1, n - q - 2 * r - 2) < r + 1:
            return "min condition fails at q=%d" % q
    # Section 10, step 1: t_0 = r <= n-1
    if r > n - 1:
        return "t0 >= n"
    T = Q * n + r
    s0 = n - Q - r - 1
    # step 6/7: agr <= 2^r * 4(n+1) 2^{-3N/4} + 2^{r - n s0} <= 2 * 2^X,
    #           X = -3N/4 + n(r+1) + r
    if not ((4 * (n + 1)).bit_length() <= n * (r + 1)):   # 4(n+1) < 2^{bitlen}
        return "4(n+1) > 2^{n(r+1)}"
    # 2^{r - n s0} <= 2^X  <=>  n*s0 >= 3N/4 - n(r+1)  <=> 4 n s0 >= 3N - 4n(r+1)
    if not (4 * n * s0 >= 3 * N - 4 * n * (r + 1)):
        return "n s0 bound fails"
    logLB = Fr(3 * N, 4) - n * (r + 1) - r - 1     # log2(1/agr) >= logLB
    if logLB <= 0:
        return "log bound not positive"
    # note's coarser forms
    if not (T >= Fr(N, 4) - n):
        return "T < N/4 - n"
    if not (logLB >= Fr(37, 50) * N - 3 * n):
        return "log bound < 37N/50 - 3n"
    # final: L >= T + (12/5) logLB > B
    if not (T + Fr(12, 5) * logLB > B):
        return "final inequality fails (exact T, exact logLB)"
    if not (Fr(1013, 500) * N - Fr(41, 5) * n > 2 * N + Fr(n, 100)):
        return "closed form 1013/500 N - 41/5 n <= 2N + n/100"
    return None


def poly_pos_from(coeffs, n0):
    """coeffs: list of Fractions c0 + c1 n + c2 n^2.  Check P(n) > 0 for all real
    n >= n0 via: P(n0) > 0 and P'(n) >= 0 on [n0, inf) (degree <= 2)."""
    c = list(coeffs) + [Fr(0)] * (3 - len(coeffs))
    P = c[0] + c[1] * n0 + c[2] * n0 * n0
    if P <= 0:
        return False
    # P'(n) = c1 + 2 c2 n ; need c2 >= 0 and P'(n0) >= 0
    if c[2] < 0:
        return False
    return c[1] + 2 * c[2] * n0 >= 0


def check_theorem2():
    t0 = time.time()
    lam_ok = 2 ** 19 < 3 ** 12
    # (a) exact per-n check, all q, n in [400, 3000]
    bad = []
    for n in range(400, 3001):
        m = thm2_exact_n(n, True)
        if m:
            bad.append((n, m))
    # (b) exact per-n check at q = Q (worst case: every condition is
    #     nonincreasing in q), n in (3000, 200000]
    for n in range(3001, 200001):
        m = thm2_exact_n(n, False)
        if m:
            bad.append((n, m))
    # (c) all real n >= 400: polynomial inequalities obtained from
    #     Delta <= n/100, r <= n/100 + 1, Q <= n/4, Q >= n/4 - 3/4.
    F = Fr
    polys = {
        # n - 1 - r >= 0
        "r<=n-1": [F(-2), F(99, 100)],
        # s0 - 2 >= n - n/4 - (n/100+1) - 1 - 2
        "s0>=2": [F(-4), F(1) - F(1, 4) - F(1, 100)],
        # n - q - 2 >= 3n/4 - 2
        "n-q-2>=0": [F(-2), F(3, 4)],
        # n - r - 1 - (r+1) >= n - 2(n/100+1) - 2
        "n-r-1>=r+1": [F(-4), F(1) - F(2, 100)],
        # n - q - 2r - 2 - (r+1) >= n - n/4 - 3(n/100+1) - 3
        "n-q-2r-2>=r+1": [F(-6), F(3, 4) - F(3, 100)],
        # logLB >= 3N/4 - n(n/100+2) - n/100 - 2  > 0
        "logLB>0": [F(-2), F(-2) - F(1, 100), F(3, 4) - F(1, 100)],
        # L - B >= (N/4 - n) + 12/5 (3N/4 - n^2/100 - 2n - n/100 - 2) - 2N - n/100
        "L>B": [F(-24, 5), F(-1) - F(12, 5) * (F(2) + F(1, 100)) - F(1, 100),
                F(1, 4) + F(12, 5) * (F(3, 4) - F(1, 100)) - 2],
        # note's form: 1013/500 N - 41/5 n - 2N - n/100 > 0
        "note 13/500 N - 821/100 n": [F(0), F(-821, 100), F(13, 500)],
    }
    poly_ok = {k: poly_pos_from(v, F(400)) for k, v in polys.items()}
    # the note's threshold n >= 316
    thr = F(821, 100) / F(13, 500)
    thr_ok = 315 < thr < 316
    # Remark: closed form also for 316 <= n < 400 (not part of Theorem 2)
    rem_bad = [n for n in range(316, 400) if thm2_exact_n(n, True)]
    ok = lam_ok and not bad and all(poly_ok.values()) and thr_ok
    detail = ("exact per-n checks n=400..200000 (all q up to 3000, q=Q beyond): %s; "
              "polynomial argument for all real n>=400: %s; threshold 821*5/13=%.3f in (315,316): %s; "
              "[remark, not used] closed form for 316..399: %s"
              % ("ok" if not bad else "FAIL %s" % bad[:3],
                 "ok" if all(poly_ok.values()) else poly_ok,
                 float(thr), thr_ok,
                 "ok" if not rem_bad else "fails at %s" % rem_bad[:5]))
    report("CERT", "Theorem 2 (2n^2+floor(n/100)+1, n>=400)", ok, detail, t0)


# ---------------------------------------------------------------------------
# Theorem 3: rational certificates (Certificate B, Section 9)
# ---------------------------------------------------------------------------

def thm3_H(e, n0, tau, zs):
    h = e + Fr(3, n0)
    lines = []          # (intercept, slope, last valid x)
    Dvals = []
    for z in zs:
        U = 1 - tau - z
        assert U > 0
        B = min(Fr(1), h / U)
        c = 1 - U - h
        w = max(Fr(0), min(B, c / 2))
        cands = [tau, h / U, h + w * (c - w)]
        if B < 1 - tau:
            cands.append(h + h / (1 - tau - B) + max(Fr(0), z - U) * B)
        D = min(cands)
        Dvals.append(D)
        lines.append((D, 1 - z + Fr(1, n0), z - Fr(1, n0)))
    allines = [(tau, Fr(0), None)] + lines       # constant line valid everywhere

    pts = {Fr(0), Fr(1)}
    for (_, _, end) in lines:
        if 0 <= end <= 1:
            pts.add(end)
    for (a1, b1, _), (a2, b2, _) in itertools.combinations(allines, 2):
        if b1 != b2:
            x = (a2 - a1) / (b1 - b2)
            if 0 <= x <= 1:
                pts.add(x)

    def env(x, strict):
        vals = []
        for (a, b, end) in allines:
            if end is None or (x < end if strict else x <= end):
                vals.append(a + b * x)
        return min(vals)

    H = Fr(0)
    for x in pts:
        q = (1 - x) ** 2 / 4
        H = max(H, q + env(x, False))
        if x < 1:
            H = max(H, q + env(x, True))
    return H, Dvals


def thm3_grid_check(e, n0, tau, zs, H, steps=20000):
    """Independent cross-check: the objective on a fine rational grid never exceeds H."""
    h = e + Fr(3, n0)
    lines = []
    for z in zs:
        U = 1 - tau - z
        B = min(Fr(1), h / U)
        c = 1 - U - h
        w = max(Fr(0), min(B, c / 2))
        cands = [tau, h / U, h + w * (c - w)]
        if B < 1 - tau:
            cands.append(h + h / (1 - tau - B) + max(Fr(0), z - U) * B)
        lines.append((min(cands), 1 - z + Fr(1, n0), z - Fr(1, n0)))
    worst = Fr(0)
    for k in range(steps + 1):
        x = Fr(k, steps)
        v = tau
        for (a, b, end) in lines:
            if x <= end:
                v = min(v, a + b * x)
        worst = max(worst, (1 - x) ** 2 / 4 + v)
    return worst <= H, worst


def check_theorem3():
    tau = Fr(113, 500)
    zs = [Fr(v, 1000) for v in (440, 490, 523, 555, 600, 640, 670, 690, 705, 708)]
    lamp = Fr(41504, 100000)
    rows = [(Fr(1, 1400), 1200), (Fr(1, 400), 2500), (Fr(1, 300), 10 ** 4),
            (Fr(1, 280), 2 * 10 ** 4), (Fr(1, 270), 2 * 10 ** 5)]
    for (e, n0) in rows:
        t0 = time.time()
        H, Dvals = thm3_H(e, n0, tau, zs)
        pos = 1 - H - Fr(1, n0) > 0
        Delta = tau - Fr(1, n0 * n0) + (1 - H - Fr(1, n0)) / lamp - 2 - e
        gok, worst = thm3_grid_check(e, n0, tau, zs, H, 4000)
        ok = pos and Delta > 0 and gok and n0 >= 14
        report("CERT", "Theorem 3 row e=%s n0=%d" % (e, n0), ok,
               "H=%.9f (exact %s), Delta=%.3e (>0: %s), 1-H-1/n0>0: %s, "
               "fine-grid objective max %.9f <= H: %s"
               % (float(H), H if len(str(H)) < 60 else "...", float(Delta), Delta > 0,
                  pos, float(worst), gok), t0)


# ---------------------------------------------------------------------------
# Theorem 1: Certificate C (Section 8)
# ---------------------------------------------------------------------------

S = 10 ** 9            # fixed-point scale
G = 10 ** 5            # z-grid step 1/10000 in units of 1e-9
NZ = 10001             # z = 0, 1e-4, ..., 1
E1 = Fr(1, 128)
N0 = 10 ** 6
H1 = cdiv(E1.numerator * S * N0 + 3 * S * E1.denominator, E1.denominator * N0)  # ceil((e+3/n0) S)
INVN = cdiv(S, N0 * N0)     # 1/N upper bound
INVn = cdiv(S, N0)          # 1/n upper bound
ITER = 3


def thm1_table(tk):
    """Tables A_0..A_3 at time tau' = tk/10000, fixed point S, rounded up.
    Returns A_3 as a list over z-index."""
    h = H1
    T = tk * G
    A = [0] * NZ
    cnt = [0] * NZ
    Uq = [0] * NZ
    for i in range(NZ):
        z = i * G
        U = S - T - z
        if U <= 0:
            A[i] = min(T, z)
            continue
        B1 = min(S, cdiv(h * S, U))                       # upper bound of min(1, h/U)
        c = z + T - h                                      # 1 - U - h, exact
        if c <= 0:
            quad = 0
        elif c <= 2 * B1:
            quad = cdiv(c * c, 4 * S)                      # c^2/4
        else:
            quad = cdiv(B1 * (c - B1), S)                  # increasing in B1 here
        A[i] = min(T, z, B1, h + quad)
        cnt[i] = min(10 ** 4, cdiv(h * 10 ** 4, U))        # intervals covering [0, h/U]
        Uq[i] = U // 10 ** 4                               # l_k U = m * U / 10^4 (exact)
        assert U % 10 ** 4 == 0
    SL = [S - m * G for m in range(10 ** 4)]
    R = [(m + 1) * G for m in range(10 ** 4)]
    for _ in range(ITER):
        AS = [a * S for a in A]
        newA = A[:]
        for i in range(NZ):
            k = cnt[i]
            if k == 0:
                continue
            den = S - i * G
            uq = Uq[i]
            best = max([cdiv(SL[m] * (h + min(R[m], cdiv(AS[m + 1], den))), S) - m * uq
                        for m in range(k)])
            if best < newA[i]:
                newA[i] = best
        A = newA
    return A


class LiChao:
    """Min Li Chao tree over integer x in [lo, hi] with integer lines y = a + b x."""

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
        self.t = {}

    def add(self, a, b):
        node, lo, hi = 1, self.lo, self.hi
        while True:
            cur = self.t.get(node)
            if cur is None:
                self.t[node] = (a, b)
                return
            mid = (lo + hi) // 2
            ca, cb = cur
            left_better = a + b * lo < ca + cb * lo
            mid_better = a + b * mid < ca + cb * mid
            if mid_better:
                self.t[node] = (a, b)
                a, b = ca, cb
            if lo == hi:
                return
            if left_better != mid_better:
                node, hi = 2 * node, mid
            else:
                node, lo = 2 * node + 1, mid + 1

    def query(self, x):
        node, lo, hi = 1, self.lo, self.hi
        best = None
        while True:
            cur = self.t.get(node)
            if cur is None:
                return best
            v = cur[0] + cur[1] * x
            if best is None or v < best:
                best = v
            if lo == hi:
                return best
            mid = (lo + hi) // 2
            if x <= mid:
                node, hi = 2 * node, mid
            else:
                node, lo = 2 * node + 1, mid + 1


def thm1_H(D, tau_units, brute_sample=200):
    """H over the 20000 x-intervals [ (K-1)/20000, K/20000 ], K = 1..20000.
    Line for grid point z (index i): D(z) + hi (1 - z + 1/n0); admissible iff
    z >= hi + 1/n0 <=> i >= ceil((K+1)/2).  Values in units of 1/(2*10^10)."""
    NK = 20000
    lines = []
    for i in range(NZ):
        S6 = 10 ** 6 - 100 * i + 1          # (1 - z + 1e-6) * 1e6
        lines.append((20 * D[i], S6))
    lc = LiChao(1, NK)
    nxt = NZ - 1                             # next line index to insert (descending)
    Hmax = 0
    argK = None
    envs = {}
    for K in range(NK, 0, -1):
        thr = (K + 2) // 2                   # ceil((K+1)/2)
        while nxt >= thr:
            a, b = lines[nxt]
            lc.add(a, b)
            nxt -= 1
        m = lc.query(K)
        env = tau_units if m is None else min(tau_units, cdiv(m, 20))
        envs[K] = env
        quarter = cdiv((NK + 1 - K) ** 2 * 10, 16)   # (1-lo)^2/4 in 1e-9 units, up
        val = quarter + env
        if val > Hmax:
            Hmax, argK = val, K
    # brute-force cross-check of the envelope on sampled intervals
    rng = random.Random(12345)
    sample = set(rng.sample(range(1, NK + 1), brute_sample)) | {1, 2, NK, NK - 1, argK}
    brute_ok = True
    for K in sample:
        thr = (K + 2) // 2
        best = None
        for i in range(thr, NZ):
            v = 20 * D[i] + (10 ** 6 - 100 * i + 1) * K
            if best is None or v < best:
                best = v
        env = tau_units if best is None else min(tau_units, cdiv(best, 20))
        # also check admissibility translation directly with rationals
        hi = Fr(K, NK)
        if thr < NZ:
            assert Fr(thr, 10 ** 4) >= hi + Fr(1, N0)
        if thr - 1 >= 0:
            assert not (Fr(thr - 1, 10 ** 4) >= hi + Fr(1, N0))
        if env != envs[K]:
            brute_ok = False
    return Hmax, argK, brute_ok


def check_theorem1(procs):
    t0 = time.time()
    tau_k = 2593
    times = [2200 + 40 * v for v in range(10)]
    assert times[-1] == 2560 and len(times) == 10
    allk = times + [tau_k]
    with Pool(min(procs, len(allk))) as pool:
        tabs = pool.map(thm1_table, allk)
    tab = dict(zip(allk, tabs))
    t_tab = time.time() - t0
    tau_units = tau_k * G
    D = []
    for i in range(NZ):
        v = tab[tau_k][i]
        for tv in times:
            v = min(v, tab[tv][i] + max(0, (tau_k - tv) * G) + INVN)
        D.append(v)
    H, argK, brute_ok = thm1_H(D, tau_units)
    H_note = 274218433
    lamp = Fr(41504, 100000)
    tau = Fr(tau_k, 10 ** 4)

    def delta(Hu):
        return tau - Fr(1, N0 * N0) + (1 - Fr(Hu, S) - Fr(1, N0)) / lamp - 2 - E1

    def delta_rounded(Hu):
        return tau - Fr(INVN, S) + (1 - Fr(Hu, S) - Fr(INVn, S)) / lamp - 2 - E1

    D_mine = delta(H)
    D_note_from_noteH = delta(H_note)
    D_note_claim = Fr(243559373703, 1297000000000000)
    ok = (H <= H_note and D_mine > 0 and delta_rounded(H) > 0
          and 1 - Fr(H, S) - Fr(1, N0) > 0 and brute_ok and N0 >= 14)
    arith_ok = (D_note_from_noteH == D_note_claim)
    detail = ("h=%d/1e9, 1/N->%d/1e9, 1/n->%d/1e9; tables (11 times x 3 iterations) %.1fs; "
              "computed H=%d/1e9 (note: %d/1e9, equal: %s) at x-interval K=%d; "
              "Delta(computed H)=%s=%.4e>0; Delta(note H)=%s, matches note's Delta: %s; "
              "envelope brute-force sample agrees: %s"
              % (H1, INVN, INVn, t_tab, H, H_note, H == H_note, argK,
                 D_mine, float(D_mine), D_note_from_noteH, arith_ok, brute_ok))
    report("CERT", "Theorem 1 certificate C (e=1/128, n0=10^6)", ok and arith_ok, detail, t0)
    return H


# ---------------------------------------------------------------------------
# Small F_2 matrix spaces: tables and subspace enumeration
# ---------------------------------------------------------------------------

def parity(x):
    return bin(x).count("1") & 1


class Frame:
    """F_2^{a x c}; matrix C encoded with entry (i,j) at bit i*c + j."""

    def __init__(self, a, c):
        self.a, self.c = a, c
        self.nb = a * c
        self.size = 1 << self.nb
        cm = (1 << c) - 1
        rows = [[(C >> (i * c)) & cm for i in range(a)] for C in range(self.size)]
        self.rows = rows
        # row functional m (a-bit): m^T C (c-bit)
        self.RV = []
        for m in range(1 << a):
            col = []
            for C in range(self.size):
                v = 0
                for i in range(a):
                    if (m >> i) & 1:
                        v ^= rows[C][i]
                col.append(v)
            self.RV.append(col)
        # column functional nu (c-bit): C nu (a-bit)
        self.CV = []
        for nu in range(1 << c):
            col = []
            for C in range(self.size):
                v = 0
                for i in range(a):
                    if parity(rows[C][i] & nu):
                        v |= 1 << i
                col.append(v)
            self.CV.append(col)

    def transpose(self, C):
        a, c = self.a, self.c
        T = 0
        for i in range(a):
            for j in range(c):
                if (C >> (i * c + j)) & 1:
                    T |= 1 << (j * a + i)
        return T

    def colspace_dim(self, C):
        cols = []
        for j in range(self.c):
            v = 0
            for i in range(self.a):
                if (C >> (i * self.c + j)) & 1:
                    v |= 1 << i
            cols.append(v)
        return rank_of(cols)


def rank_of(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def span(basis):
    el = [0]
    for v in basis:
        el = el + [e ^ v for e in el]
    return el


def reduce_basis(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return basis


def dim_of(elems):
    return len(elems).bit_length() - 1


def pivot_sets(nbits):
    out = []
    for k in range(nbits + 1):
        out.extend(itertools.combinations(range(nbits), k))
    return out


def bases_for_pivots(piv):
    """All RREF bases with leading (highest) bits piv."""
    pset = set(piv)
    frees = [[q for q in range(p) if q not in pset] for p in piv]
    choices = []
    for p, fr in zip(piv, frees):
        opts = []
        for bits in range(1 << len(fr)):
            v = 1 << p
            for t, q in enumerate(fr):
                if (bits >> t) & 1:
                    v |= 1 << q
            opts.append(v)
        choices.append(opts)
    for combo in itertools.product(*choices):
        yield combo


def all_subspaces(nbits):
    for piv in pivot_sets(nbits):
        for b in bases_for_pivots(piv):
            yield b


def gauss_binom(a, b, q=2):
    if b < 0 or b > a:
        return 0
    num = 1
    den = 1
    for i in range(b):
        num *= q ** (a - i) - 1
        den *= q ** (b - i) - 1
    return num // den


# ---------------------------------------------------------------------------
# Moves and the floor-chain lemma
# ---------------------------------------------------------------------------

class Mover:
    def __init__(self, a, c):
        self.F = Frame(a, c)
        self.a, self.c = a, c
        F = self.F
        # bilinear m^T C nu
        self.BIL = {}
        for m in range(1 << a):
            for nu in range(1 << c):
                rv = F.RV[m]
                self.BIL[(m, nu)] = [parity(rv[C] & nu) for C in range(F.size)]

    def alive_row(self, m, K):
        rv = self.F.RV[m]
        return any(rv[C] for C in K)

    def alive_col(self, nu, K):
        cv = self.F.CV[nu]
        return any(cv[C] for C in K)

    def col_kernel(self, K):
        return [nu for nu in range(1 << self.c) if not self.alive_col(nu, K)]

    def row_kernel(self, K):
        return [m for m in range(1 << self.a) if not self.alive_row(m, K)]

    def move_P(self, K, Mb, Qb):
        """Validity by definition; returns destination or None if invalid."""
        if len(Mb) + len(Qb) == 0:
            return None
        bils = [self.BIL[(m, nu)] for m in Mb for nu in Qb]
        K0 = [C for C in K if not any(t[C] for t in bils)]
        for m in span(Mb)[1:]:
            if not self.alive_row(m, K0):
                return None
        for nu in span(Qb)[1:]:
            if not self.alive_col(nu, K0):
                return None
        RVs = [self.F.RV[m] for m in Mb]
        CVs = [self.F.CV[nu] for nu in Qb]
        return [C for C in K if not any(r[C] for r in RVs) and not any(cv[C] for cv in CVs)]


def complement_basis(sub_elems, ambient_basis):
    cur = set(sub_elems)
    out = []
    for v in ambient_basis:
        if v not in cur:
            out.append(v)
            cur |= {e ^ v for e in cur}
    return out


def floor_chain_construct(mv, W):
    """Run the construction of the proof of Lemma 2.1 (column orientation),
    checking every move against the definitions.  Returns directions dropped;
    raises AssertionError on failure."""
    c = mv.c
    d = dim_of(W)
    assert d >= 1
    J = mv.col_kernel(W)
    gamma = c - dim_of(J)
    Rb = complement_basis(J, [1 << j for j in range(c)])
    assert len(Rb) == gamma and gamma >= 1
    k = cdiv(d, gamma)
    bound = gamma - 1 + k
    if k == 1:
        dest = mv.move_P(W, [], Rb)
        assert dest is not None, "P(0,R) invalid"
        assert dest == [0], "P(0,R) destination nonzero"
        total = gamma
    else:
        m = next(x for x in range(1, 1 << mv.a) if mv.alive_row(x, W))
        rv = mv.F.RV[m]
        Wp = [C for C in W if rv[C] == 0]
        u = d - dim_of(Wp)
        assert 1 <= u <= gamma < d
        Rspan = span(Rb)
        Nel = [nu for nu in Rspan if not mv.alive_col(nu, Wp)]
        b = dim_of(Nel)
        Nb = reduce_basis(Nel)
        gp = gamma - b
        assert c - dim_of(mv.col_kernel(Wp)) == gp and gp > 0
        Wpset = set(Wp)
        if u <= b:
            dest = mv.move_P(W, [], Nb)
            assert dest is not None, "P(0,N) invalid"
            assert Wpset <= set(dest)
            sub = floor_chain_construct(mv, Wp)
            total = b + sub
        else:
            bils = [mv.BIL[(m, nu)] for nu in Nb]
            Z = [C for C in W if not any(t[C] for t in bils)]
            assert mv.alive_row(m, Z)
            Del = [nu for nu in span(Nb) if not mv.alive_col(nu, Z)]
            Eb = complement_basis(Del, Nb)
            W1 = W
            if dim_of(Del) > 0:
                W1 = mv.move_P(W, [], reduce_basis(Del))
                assert W1 is not None, "P(0,D) invalid"
            assert set(Z) <= set(W1) and Wpset <= set(W1)
            dest = mv.move_P(W1, [m], Eb)
            assert dest is not None, "P(<m>,E) invalid"
            assert Wpset <= set(dest)
            sub = floor_chain_construct(mv, Wp)
            total = b + 1 + sub
    assert total >= bound, "construction total %d < bound %d" % (total, bound)
    return total


_MV = {}


def _get_mover(a, c):
    key = (a, c)
    if key not in _MV:
        _MV[key] = Mover(a, c)
    return _MV[key]


def _fc_check_one(a, c, basis):
    """Check floor-chain construction for W and its transpose (row orientation)."""
    mv = _get_mover(a, c)
    W = span(basis)
    floor_chain_construct(mv, W)
    mvT = _get_mover(c, a)
    WT = [mv.F.transpose(C) for C in W]
    floor_chain_construct(mvT, WT)


def _fc_worker(args):
    a, c, pivs = args
    n = 0
    for piv in pivs:
        if len(piv) == 0:
            continue
        for b in bases_for_pivots(piv):
            try:
                _fc_check_one(a, c, b)
            except AssertionError as ex:
                return (n, "W basis %s: %s" % (b, ex))
            n += 1
    return (n, None)


def _fc_sample_worker(args):
    a, c, bases = args
    n = 0
    for b in bases:
        try:
            _fc_check_one(a, c, b)
        except AssertionError as ex:
            return (n, "W basis %s: %s" % (b, ex))
        n += 1
    return (n, None)


def exact_chain_table(a, c):
    """Exact chain(K) for every subspace K of F_2^{a x c} by dynamic programming."""
    mv = Mover(a, c)
    subs = []
    for b in all_subspaces(a * c):
        subs.append((len(b), frozenset(span(b))))
    subs.sort(key=lambda t: t[0])
    Ms = [reduce_basis(list(b)) for b in all_subspaces(a)]
    Qs = [reduce_basis(list(b)) for b in all_subspaces(c)]
    chain = {}
    bydim = {}
    for dK, K in subs:
        bydim.setdefault(dK, []).append(K)
    for dK, K in subs:
        Kl = sorted(K)
        best = 0
        for Mb in Ms:
            for Qb in Qs:
                if len(Mb) + len(Qb) == 0:
                    continue
                dest = mv.move_P(Kl, Mb, Qb)
                if dest is None:
                    continue
                fd = frozenset(dest)
                assert fd < K
                best = max(best, len(Mb) + len(Qb) + chain[fd])
        if dK > 0:
            for H in bydim[dK - 1]:
                if H < K:
                    best = max(best, chain[H])
        chain[K] = best
    return mv, chain


def check_floor_chain_exact():
    for (a, c) in [(2, 2), (2, 3), (3, 2)]:
        t0 = time.time()
        mv, chain = exact_chain_table(a, c)
        bad = 0
        cnt = 0
        for K, ch in chain.items():
            d = dim_of(list(K))
            if d == 0:
                continue
            cnt += 1
            gamma = c - dim_of(mv.col_kernel(list(K)))
            alpha = a - dim_of(mv.row_kernel(list(K)))
            j = alpha * gamma - d
            cbar = max(alpha, gamma)
            b1 = gamma - 1 + cdiv(d, gamma)
            b2 = alpha - 1 + cdiv(d, alpha)
            b3 = alpha + gamma - 1 - j // cbar
            if not (j >= 0 and ch >= b1 and ch >= b2 and ch >= b3):
                bad += 1
            # construction also checked
            floor_chain_construct(mv, sorted(K))
        report("SANITY", "floor-chain lemma, exact chain by DP, %dx%d" % (a, c), bad == 0,
               "%d nonzero subspaces (expected %d); chain >= gamma-1+ceil(d/gamma), "
               "alpha-1+ceil(d/alpha), symmetric form; proof construction verified move by move"
               % (cnt, sum(gauss_binom(a * c, k) for k in range(1, a * c + 1))), t0)


def check_floor_chain_3x3(procs, deep):
    t0 = time.time()
    a = c = 3
    pivs = [p for p in pivot_sets(9) if len(p) > 0]
    total_expected = sum(gauss_binom(9, k) for k in range(1, 10))
    if deep:
        chunks = [(a, c, pivs[i::procs * 8]) for i in range(procs * 8)]
        with Pool(procs) as pool:
            res = pool.map(_fc_worker, chunks)
        n = sum(r[0] for r in res)
        errs = [r[1] for r in res if r[1]]
        ok = not errs and n == total_expected
        report("SANITY", "floor-chain construction, ALL subspaces of F_2^{3x3} (both orientations)",
               ok, "%d of %d nonzero subspaces checked; %s"
               % (n, total_expected, "no failure" if not errs else errs[:2]), t0)
        return
    # default: exhaustive for dim <= 2 and >= 7, random sample otherwise
    ex_p = [p for p in pivs if len(p) <= 2 or len(p) >= 7]
    chunks = [(a, c, ex_p[i::procs * 4]) for i in range(procs * 4)]
    rng = random.Random(2026)
    sample = []
    for _ in range(40000):
        k = rng.randint(3, 6)
        while True:
            vecs = [rng.randrange(1, 512) for _ in range(k)]
            if rank_of(vecs) == k:
                break
        sample.append(tuple(vecs))
    schunks = [(a, c, sample[i::procs * 4]) for i in range(procs * 4)]
    with Pool(procs) as pool:
        res = pool.map(_fc_worker, chunks)
        res2 = pool.map(_fc_sample_worker, schunks)
    n = sum(r[0] for r in res)
    n2 = sum(r[0] for r in res2)
    exp = sum(gauss_binom(9, k) for k in (1, 2, 7, 8, 9))
    errs = [r[1] for r in res + res2 if r[1]]
    ok = not errs and n == exp
    report("SANITY", "floor-chain construction, F_2^{3x3} (both orientations)", ok,
           "all %d subspaces of dim 1,2,7,8,9 + %d random of dim 3..6 (full run: --deep); %s"
           % (n, n2, "no failure" if not errs else errs[:2]), t0)


# ---------------------------------------------------------------------------
# Lemma 3.4 Gaussian binomials and rank probabilities
# ---------------------------------------------------------------------------

def count_rank(n, s):
    num = 1
    for i in range(s):
        num *= (2 ** n - 2 ** i) ** 2
    den = 1
    for i in range(s):
        den *= 2 ** s - 2 ** i
    return num // den


def check_gaussian():
    t0 = time.time()
    ok = True
    for a in range(0, 81):
        for b in range(0, a + 1):
            g = gauss_binom(a, b)
            lo = 2 ** (b * (a - b))
            if not (lo <= g <= 4 * lo):
                ok = False
    # infinite product bound: partial products stay >= 9/32 (and the bound's derivation)
    p = Fr(1)
    prod_ok = True
    for j in range(1, 200):
        p *= 1 - Fr(1, 2 ** j)
        if p < Fr(9, 32) or p <= Fr(1, 4):
            prod_ok = False
    der_ok = Fr(1, 2) * Fr(3, 4) * (1 - Fr(1, 4)) == Fr(9, 32)   # sum_{j>=3} 2^-j = 1/4
    # rank probabilities: exact count formula vs brute force (n<=4) and bound (n<=40)
    rank_ok = True
    for n in range(1, 41):
        tot = 0
        for s in range(n + 1):
            cr = count_rank(n, s)
            tot += cr
            if not (cr * 2 ** ((n - s) ** 2) <= 4 * 2 ** (n * n)):
                rank_ok = False
            if not (cr <= gauss_binom(n, s) * 2 ** (n * s)):
                rank_ok = False
        if tot != 2 ** (n * n):
            rank_ok = False
    brute_ok = True
    for n in range(1, 5):
        F = Frame(n, n)
        hist = [0] * (n + 1)
        for C in range(F.size):
            hist[rank_of(F.rows[C])] += 1
        if hist != [count_rank(n, s) for s in range(n + 1)]:
            brute_ok = False
    # column space uniform given rank (n = 3, brute force)
    unif_ok = True
    n = 3
    F = Frame(3, 3)
    by = {}
    for C in range(F.size):
        cols = []
        for j in range(3):
            v = 0
            for i in range(3):
                if (C >> (i * 3 + j)) & 1:
                    v |= 1 << i
            cols.append(v)
        key = frozenset(span(reduce_basis(cols)))
        by[key] = by.get(key, 0) + 1
    per_dim = {}
    for key, v in by.items():
        per_dim.setdefault(dim_of(list(key)), set()).add(v)
    if any(len(s) != 1 for s in per_dim.values()):
        unif_ok = False
    ok = ok and prod_ok and der_ok and rank_ok and brute_ok and unif_ok
    report("SANITY", "Lemma 3.4 Gaussian binomial / rank bounds", ok,
           "2^{b(a-b)} <= [a;b]_2 <= 4*2^{b(a-b)} for a<=80: ok=%s; prod(1-2^-j) >= 9/32: %s; "
           "Pr[rank=s] <= 4*2^{-(n-s)^2} for n<=40: %s; rank counts vs brute force n<=4: %s; "
           "col space uniform given rank (n=3): %s" % (ok, prod_ok, rank_ok, brute_ok, unif_ok), t0)


# ---------------------------------------------------------------------------
# Lemmas 3.1 / 3.2: agreement, brute force
# ---------------------------------------------------------------------------

def affine_tables(nv):
    """All affine functions on nv bits as truth-table ints over 2^nv points."""
    pts = 1 << nv
    out = []
    for coef in range(1 << nv):
        for c0 in (0, 1):
            tt = 0
            for x in range(pts):
                if parity(x & coef) ^ c0:
                    tt |= 1 << x
            out.append(tt)
    return out


def best_agreement(funcs, nv):
    """max over affine maps of #points where all coordinates agree."""
    pts = 1 << nv
    full = (1 << pts) - 1
    aff = affine_tables(nv)
    best = 0

    def rec(i, S):
        nonlocal best
        if i == len(funcs):
            best = max(best, bin(S).count("1"))
            return
        f = funcs[i]
        for A in aff:
            S2 = S & ~(f ^ A) & full
            if bin(S2).count("1") > best:
                rec(i + 1, S2)
    rec(0, full)
    return best


def check_lemma_3_1():
    t0 = time.time()
    ok = True
    # gate fact: uv equals exactly three of 0, u, v, u+v+1
    fact = all(sum(1 for (u, v) in itertools.product((0, 1), repeat=2)
                   if (u & v) == [0, u, v, u ^ v ^ 1][k]) == 3 for k in range(4))
    rng = random.Random(7)
    nv = 4
    pts = 1 << nv
    full = (1 << pts) - 1
    aff = affine_tables(nv)
    var = [sum(1 << x for x in range(pts) if (x >> i) & 1) for i in range(nv)]
    tested = 0
    for trial in range(250):
        s = rng.randint(0, 4)
        r = rng.randint(1, 2)
        wires = list(var)                    # functions available
        for _ in range(s):
            def rnd_aff():
                v = full if rng.random() < 0.5 else 0
                for w in wires:
                    if rng.random() < 0.5:
                        v ^= w
                return v
            g = rnd_aff() & rnd_aff()
            wires.append(g)
        outs = []
        for _ in range(r):
            v = full if rng.random() < 0.5 else 0
            for w in wires:
                if rng.random() < 0.5:
                    v ^= w
            outs.append(v)
        agr = best_agreement(outs, nv)
        if Fr(agr, pts) < Fr(3, 4) ** s:
            ok = False
        tested += 1
    report("SANITY", "Lemma 3.1 agreement >= (3/4)^s (random circuits, 4 inputs)", ok and fact,
           "AND = exactly 3 of {0,u,v,u+v+1}: %s; %d random XOR-AND circuits (s<=4 gates, <=2 outputs) "
           "brute-forced over all affine maps" % (fact, tested), t0)


def bilinear_truth_tables(a, n, c, K_basis):
    """Truth tables of f_C for C in basis, inputs X (a x n) then Y (n x c)."""
    nx, ny = a * n, n * c
    nv = nx + ny
    tts = []
    for Cm in K_basis:
        tt = 0
        for inp in range(1 << nv):
            Xb = inp & ((1 << nx) - 1)
            Yb = inp >> nx
            v = 0
            for i in range(a):
                for k in range(n):
                    if not (Xb >> (i * n + k)) & 1:
                        continue
                    for j in range(c):
                        if (Cm >> (i * c + j)) & 1 and (Yb >> (k * c + j)) & 1:
                            v ^= 1
            if v:
                tt |= 1 << inp
        tts.append(tt)
    return tts, nv


def prob_XY_in(a, n, c, Dset):
    nx, ny = a * n, n * c
    hits = 0
    for Xb in range(1 << nx):
        for Yb in range(1 << ny):
            P = 0
            for i in range(a):
                for j in range(c):
                    v = 0
                    for k in range(n):
                        v ^= ((Xb >> (i * n + k)) & 1) & ((Yb >> (k * c + j)) & 1)
                    if v:
                        P |= 1 << (i * c + j)
            if P in Dset:
                hits += 1
    return Fr(hits, 1 << (nx + ny))


def perp(a, c, K):
    return [D for D in range(1 << (a * c)) if all(parity(C & D) == 0 for C in K)]


def check_lemma_3_2():
    t0 = time.time()
    ok = True
    cnt = 0
    shapes = [((1, 2, 2), None), ((2, 1, 2), None), ((2, 2, 1), None), ((1, 3, 2), None),
              ((2, 2, 2), 1)]
    for (a, n, c), maxdim in shapes:
        subs = [b for b in all_subspaces(a * c) if len(b) >= 1 and (maxdim is None or len(b) <= maxdim)]
        if (a, n, c) == (2, 2, 2):
            # all of dim 1, plus a few of dim 2
            rng = random.Random(3)
            two = [b for b in all_subspaces(4) if len(b) == 2]
            subs += rng.sample(two, 4)
        for b in subs:
            K = span(b)
            tts, nv = bilinear_truth_tables(a, n, c, b)
            agr = Fr(best_agreement(tts, nv), 1 << nv)
            rhs = prob_XY_in(a, n, c, set(perp(a, c, K)))
            # also Pr[F_K = 0] directly
            zero = (1 << (1 << nv)) - 1
            for t in tts:
                zero &= ~t
            pz = Fr(bin(zero & ((1 << (1 << nv)) - 1)).count("1"), 1 << nv)
            if not (agr == rhs == pz):
                ok = False
            cnt += 1
    report("SANITY", "Lemma 3.2 agr(F_K) = Pr[XY in K^perp] (brute force)", ok,
           "%d (shape, K) pairs over shapes 1x2x2, 2x1x2, 2x2x1, 1x3x2 (all K) and 2x2x2 "
           "(dim K <= 2, partial); max over all affine maps" % cnt, t0)


# ---------------------------------------------------------------------------
# Lemma 3.3 density identity and Lemma 3.5 counting, small n
# ---------------------------------------------------------------------------

def check_density():
    t0 = time.time()
    ok = True
    cnt = 0
    e_ok = True
    d_ok = True
    for n in (2, 3):
        F = Frame(n, n)
        N = n * n
        nb = N
        # distribution of XY and of col(X)
        prod = [0] * (1 << nb)
        colX = {}

        def cols_of(X):
            out = []
            for j in range(n):
                v = 0
                for i in range(n):
                    if (X >> (i * n + j)) & 1:
                        v |= 1 << i
                out.append(v)
            return out
        for X in range(1 << nb):
            key = frozenset(span(reduce_basis(cols_of(X))))
            colX[key] = colX.get(key, 0) + 1
            for Y in range(1 << nb):
                P = 0
                for i in range(n):
                    xr = (X >> (i * n)) & ((1 << n) - 1)
                    v = 0
                    for k in range(n):
                        if (xr >> k) & 1:
                            v ^= (Y >> (k * n)) & ((1 << n) - 1)
                    P |= v << (i * n)
                prod[P] += 1
        tot = 1 << (2 * nb)

        def colspace(T):
            return frozenset(span(reduce_basis(cols_of(T))))
        cs = [colspace(T) for T in range(1 << nb)]
        rk = [dim_of(list(cs[T])) for T in range(1 << nb)]
        # Lemma 3.5(E): Pr[XY = T] <= 16(n+1) 2^{-N + (n-r)^2/4}
        for T in range(1 << nb):
            p = Fr(prod[T], tot)
            r = rk[T]
            lhs = (p * 2 ** N / (16 * (n + 1))) ** 4
            if not (lhs <= 2 ** ((n - r) ** 2)):
                e_ok = False
        if n == 2:
            Ds = [span(b) for b in all_subspaces(nb)]
        else:
            rng = random.Random(11)
            Ds = [[0], list(range(1 << nb))]
            for _ in range(150):
                k = rng.randint(1, 8)
                while True:
                    vecs = [rng.randrange(1, 1 << nb) for _ in range(k)]
                    if rank_of(vecs) == k:
                        break
                Ds.append(span(vecs))
            # structured: R (x) F^n and F^n (x) Q type
            Ds.append([T for T in range(1 << nb) if cs[T] <= frozenset(span([1]))])
        subsR = {}
        for key in colX:
            subsR[key] = True
        allR = [frozenset(span(b)) for b in all_subspaces(n)]
        for D0 in Ds:
            Dset = set(D0)
            lhs = Fr(sum(prod[T] for T in D0), tot)
            rhs = Fr(0)
            for R in allR:
                pr = Fr(colX.get(R, 0), 1 << nb)
                if pr == 0:
                    continue
                dR = dim_of([T for T in D0 if cs[T] <= R])
                rhs += pr * Fr(2) ** (dR - n * dim_of(list(R)))
            if lhs != rhs:
                ok = False
            # Lemma 3.5(D): a_r <= [n;r]/[s;r] max_{dim M=s} 2^{d_M}
            for r in range(n + 1):
                a_r = sum(1 for T in D0 if rk[T] == r)
                for s in range(r, n + 1):
                    mx = max(2 ** dim_of([T for T in D0 if cs[T] <= R]) for R in allR
                             if dim_of(list(R)) == s)
                    if not (Fr(a_r) <= Fr(gauss_binom(n, r), gauss_binom(s, r)) * mx
                            and Fr(gauss_binom(n, r), gauss_binom(s, r)) <= 4 * Fr(2) ** (r * (n - s))):
                        d_ok = False
                if a_r > len(D0):
                    d_ok = False
            cnt += 1
    report("SANITY", "Lemma 3.3 density identity (n=2 all D0, n=3 sampled D0)", ok,
           "%d subspaces D0, exact rationals" % cnt, t0)
    report("SANITY", "Lemma 3.5 (D),(E) counting bounds, n=2,3", d_ok and e_ok,
           "(D): %s, (E) Pr[XY=T] <= 16(n+1)2^{-N+(n-r)^2/4} for all T: %s" % (d_ok, e_ok), t0)


# ---------------------------------------------------------------------------
# Lemma 5.4 projection lemma (P*), and the cautionary variants
# ---------------------------------------------------------------------------

def check_projection():
    t0 = time.time()
    ok = True
    found = {}
    count = 0
    for (a, c) in [(2, 2), (2, 3), (3, 2)]:
        mv = Mover(a, c)
        F = mv.F
        Ms = [span(list(b)) for b in all_subspaces(a)]
        Js = [span(list(b)) for b in all_subspaces(c)]
        allC = range(F.size)
        # matrices with all rows in J  (F^a (x) J) ; column space in M and rows in J (M (x) J)
        rowsets = {}
        for J in Js:
            Jset = set(J)
            rowsets[tuple(J)] = [C for C in allC if all(r in Jset for r in F.rows[C])]
        colsp = {}
        for C in allC:
            cols = []
            for j in range(c):
                v = 0
                for i in range(a):
                    if (C >> (i * c + j)) & 1:
                        v |= 1 << i
                cols.append(v)
            colsp[C] = frozenset(span(reduce_basis(cols)))
        for b in all_subspaces(a * c):
            K = span(b)
            Kp = set(perp(a, c, K))
            for M in Ms:
                Mset = frozenset(M)
                s = dim_of(M)
                Mb = reduce_basis(M)
                for J in Js:
                    Jb = reduce_basis(J)
                    bils = [mv.BIL[(m, nu)] for m in Mb for nu in Jb]
                    Z = [C for C in K if not any(t[C] for t in bils)]
                    J0 = [nu for nu in J if not mv.alive_col(nu, Z)]
                    j = dim_of(J0)
                    FJ = rowsets[tuple(J)]
                    lhs = dim_of([C for C in FJ if C in Kp])
                    MJ = [C for C in FJ if colsp[C] <= Mset]
                    dMJ = dim_of([C for C in MJ if C in Kp])
                    if not (lhs >= (a - s) * j + dMJ):
                        ok = False
                    if not ((a - s) * j <= lhs):
                        ok = False
                    # variants (expected false somewhere)
                    if (a - s) * dim_of(J) + dMJ > lhs:
                        found.setdefault(("J0->J", a, c), True)
                    FJ0 = rowsets[tuple(sorted(J0))] if tuple(sorted(J0)) in rowsets else \
                        [C for C in allC if all(r in set(J0) for r in F.rows[C])]
                    dJ0 = dim_of([C for C in FJ0 if C in Kp])
                    if (a - s) * j > dJ0:
                        found.setdefault(("rhs d'_J0", a, c), True)
                    if a * j > lhs:
                        found.setdefault(("no quotient a*j<=d'_J", a, c), True)
                    count += 1
    variants = ["J0->J", "rhs d'_J0", "no quotient a*j<=d'_J"]
    desc = []
    for v in variants:
        desc.append("%s: cex in 2x3 %s, 3x2 %s" % (v, found.get((v, 2, 3), False),
                                                   found.get((v, 3, 2), False)))
    report("SANITY", "Lemma 5.4 projection lemma (P*) on 2x2, 2x3, 3x2", ok,
           "%d (K,M,J) triples; counterexamples to the cautioned variants: %s"
           % (count, "; ".join(desc)), t0)
    return found


# ---------------------------------------------------------------------------

def main():
    deep = "--deep" in sys.argv
    procs = 4
    if "--procs" in sys.argv:
        procs = int(sys.argv[sys.argv.index("--procs") + 1])
    T0 = time.time()
    print("verify.py: mode=%s, processes=%d" % ("deep" if deep else "default", procs))
    print("CERT = certificate used by a proof; SANITY = small-instance sanity check, not a proof")
    check_lambda_facts()
    check_prop_11_1_numbers()
    check_lemma_7_1_numbers()
    check_theorem2()
    check_theorem3()
    check_theorem1(procs)
    check_gaussian()
    check_lemma_3_1()
    check_lemma_3_2()
    check_density()
    check_projection()
    check_floor_chain_exact()
    check_floor_chain_3x3(procs, deep)
    npass = sum(RESULTS)
    print("SUMMARY: %d/%d checks passed, total %.1fs" % (npass, len(RESULTS), time.time() - T0))
    sys.exit(0 if npass == len(RESULTS) else 1)


if __name__ == "__main__":
    main()
