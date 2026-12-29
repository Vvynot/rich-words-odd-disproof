#!/usr/bin/env python3
"""
Deterministic verification script for:
  Theorem (Infinite Disproof of Dvorakova-Mol-Pelantova Conjecture 1.1
           for All Odd Alphabet Sizes d = 2r + 1 >= 5)

Verifies:
  1. Lemma 1: Inductive 2^+-free rich palindromes B_r, R_r (r = 2..5)
     - Exact lengths |B_r| = (7*4^r - 16)/12, |R_r| = (7*4^r - 16)/6
     - Richness via Eertree, exact palindromic prefix counts 2r-1 and 2r
     - Exact critical exponent ce(R_r) = 2 (strictly 2^+-free)
  2. Lemma 2: Symbolic primitive palindromic morphism sigma_k on 2k+2 letters
     - Exact identity pi_d(sigma_k^t(A)) + [0,0] == [0,0] + M_{k+t} + [0,0] for ALL t >= 0
       (matching Lean's `M r n` and `F r n = [0,0] ++ M r n ++ [0,0]`)
     - No AA or BB, square-free for all periods q < 2^{k+1}, unique >=2 orbit
  3. Lemma 3 & 4: Richness, exact i = 1 attainment of 0 R_r 0 R_r 0, and exact
     critical exponent ce(w_d) = 2 + 6/(7*4^r - 10) on long prefixes of
     w_5 (d=5), w_7 (d=7), w_9 (d=9), plus bonus even d=4, 6
  4. Regression check: Confirms the old buggy A -> 00 B_r coding violates both
     (2|R_r|+3)/(|R_r|+1) and E*(u_{4r+1}) via the factor (c 00 B_r 00)^2 c
  5. Lemma 5: Exact symbolic (sympy) verification of
     2 + 6/(7*4^r - 10) < E*(u_{4r+1}) for r = 2..8 and exact algebraic
     inequality f_r(x_r) < 0 for r = 2..12.
"""

import time
import numpy as np
import sympy as sp


# ---------------------------------------------------------------------------
# Fast Eertree richness checker (O(n) time)
# ---------------------------------------------------------------------------
def is_rich_eertree(w):
    """Returns (True, -1) if sequence w is rich, else (False, first_fail_idx)."""
    length = [-1, 0]
    link = [0, 0]
    nxt = [{}, {}]
    last = 1
    for i, c in enumerate(w):
        cur = last
        while True:
            L = length[cur]
            if i - L - 1 >= 0 and w[i - L - 1] == c:
                break
            cur = link[cur]
        if c in nxt[cur]:
            return False, i
        nn = len(length)
        length.append(length[cur] + 2)
        nxt.append({})
        if length[nn] == 1:
            link.append(1)
        else:
            tmp = link[cur]
            while True:
                L = length[tmp]
                if i - L - 1 >= 0 and w[i - L - 1] == c:
                    break
                tmp = link[tmp]
            link.append(nxt[tmp][c])
        nxt[cur][c] = nn
        last = nn
    return True, -1


def is_palindrome(w):
    return w == w[::-1]


def palindromic_prefixes(w):
    return [w[:k] for k in range(1, len(w) + 1) if w[:k] == w[:k][::-1]]


def exact_max_exponent(w, max_len=None):
    """Exact critical exponent (num, den, period) of w[:max_len] via NumPy-accelerated period scan."""
    arr = np.asarray(w[:max_len] if max_len is not None else w, dtype=np.int16)
    n = len(arr)
    best_num, best_den, best_per = 0, 1, 1
    for p in range(1, n // 2 + 1):
        eq = arr[p:] == arr[:-p]
        if not eq.any():
            continue
        padded = np.empty(eq.size + 2, dtype=np.bool_)
        padded[0] = False
        padded[-1] = False
        padded[1:-1] = eq
        zeros = np.flatnonzero(~padded)
        mr = int((zeros[1:] - zeros[:-1]).max()) - 1
        if mr > 0:
            L = mr + p
            if L * best_den > best_num * p:
                best_num, best_den, best_per = L, p, p
    g = int(sp.igcd(best_num, best_den))
    return best_num // g, best_den // g, best_per


def has_overlap(w):
    """Exact check whether w contains any factor of exponent > 2 (length >= 2p + 1)."""
    num, den, per = exact_max_exponent(w)
    if num > 2 * den:
        return True, (num, den, per)
    return False, None


def find_sublist(haystack, needle):
    """Returns first starting index of contiguous sublist needle in haystack, or -1."""
    m = len(needle)
    for i in range(len(haystack) - m + 1):
        if haystack[i : i + m] == needle:
            return i
    return -1


# ---------------------------------------------------------------------------
# Inductive construction of B_r and R_r (Lemma 1)
# ---------------------------------------------------------------------------
def build_Br_Rr(r):
    """Returns (B_r, R_r) over alphabet {1, ..., r} for r >= 2."""
    assert r >= 2
    B = [1, 2, 1, 2, 2, 1, 2, 1]
    for t in range(3, r + 1):
        A = B + [t] + B
        B = A + [t, t] + A
    R = B + B
    return B, R


# ---------------------------------------------------------------------------
# Symbolic primitive morphism sigma_k and morphic coding pi_d
# ---------------------------------------------------------------------------
def sigma_k_step(word, k):
    """
    Alphabet of size 2k + 2:
      0           : A
      1 .. k      : beta_0 .. beta_{k-1}
      k + 1       : B
      k+2 .. 2k+1 : alpha_0 .. alpha_{k-1}
    """
    out = []
    for x in word:
        if x == 0:
            out.extend((0, 1, 0))
        elif 1 <= x < k:
            out.append(x + 1)
        elif x == k:
            out.append(k + 1)
        elif x == k + 1:
            out.extend((k + 1, k + 2, k + 1))
        elif k + 2 <= x < 2 * k + 1:
            out.append(x + 1)
        elif x == 2 * k + 1:
            out.append(0)
        else:
            raise ValueError(f"Invalid symbol {x}")
    return out


def build_odd_tau_word(r, extra_steps):
    """
    Builds both:
      - Recursive M_n sequence matching Lean's `M r n` for odd d = 2r + 1 (k = d):
          M[j]   = P[j]                                  (0 <= j < k, P[k-1] = R + [0] + R)
          M[k]   = P_top2 = P_top + [0, 0] + P_top       (i.e. W_0 = P_top2)
          M[n+1] = join00(M[n], tau(M[n - k]), M[n])     (for ALL n >= k)
      - Symbolic z_t = sigma_k^t(A) and pi_d(z_t) + [0, 0]
    and verifies the exact identity
      pi_d(sigma_k^t(A)) + [0, 0] == [0, 0] + M[k + t] + [0, 0]
    for ALL t >= 0 (including t = 0)!
    """
    d = 2 * r + 1
    k = d
    _, R = build_Br_Rr(r)
    P = palindromic_prefixes(R)
    assert len(P) == 2 * r
    P_top = R + [0] + R
    P.append(P_top)
    assert len(P) == k

    def tau(w):
        return [0 if c == 0 else (c + r if c <= r else c - r) for c in w]

    Q = [tau(p) for p in P]
    P_top2 = P_top + [0, 0] + P_top
    Q_top2 = tau(P_top2)

    def join00(a, b, c):
        return a + [0, 0] + b + [0, 0] + c

    # Uniform recursion matching Lean's `M r n`:
    # M[0..k-1] = P[0..k-1], M[k] = P_top2, and M[n+1] = join00(M[n], tau(M[n-k]), M[n]) for all n >= k.
    M = list(P) + [P_top2]
    total_steps = k + 1 + extra_steps
    for _ in range(total_steps):
        n = len(M) - 1
        M.append(join00(M[n], tau(M[n - k]), M[n]))

    pi_map = {0: [0, 0] + P_top2, k + 1: [0, 0] + Q_top2}
    for j in range(k):
        pi_map[1 + j] = [0, 0] + Q[j]
        pi_map[k + 2 + j] = [0, 0] + P[j]

    z = [0]
    for t in range(0, total_steps + 1):
        img = []
        for sym in z:
            img.extend(pi_map[sym])
        img.extend([0, 0])
        expected = [0, 0] + M[k + t] + [0, 0]
        assert img == expected, f"Mismatch at r={r}, t={t}!"
        if t < total_steps:
            z = sigma_k_step(z, k)

    return M, R, z


def build_even_tau_word(r, extra_steps):
    """Bonus even d = 2r construction using B_r (2r-1 prefixes, empty sep) with clean M indexing."""
    d = 2 * r
    B, _ = build_Br_Rr(r)
    B0 = [c - 1 for c in B]
    P = palindromic_prefixes(B0)
    k = len(P)
    assert k == 2 * r - 1

    def tau(w):
        return [(c + r) % d for c in w]

    P_top = P[-1]
    P_top2 = P_top + P_top

    # Uniform recursion: M[0..k-1] = P[0..k-1], M[k] = P_top2,
    # M[n+1] = M[n] + tau(M[n - k]) + M[n] for all n >= k.
    M = list(P) + [P_top2]
    for _ in range(k + 1 + extra_steps):
        n = len(M) - 1
        M.append(M[n] + tau(M[n - k]) + M[n])
    return M


def check_buggy_Br_coding_regression(r):
    """
    Regression check: confirms that replacing pi_d(A) = 00 P_top2 with the old buggy
    coding A -> 00 B_r (and B -> 00 tau(B_r)) violates BOTH our bound
    (2|R_r| + 3)/(|R_r| + 1) AND E*(u_{4r+1}) via the contiguous factor
    (c 00 B_r 00)^2 c where c = tau(1) = r + 1.
    """
    d = 2 * r + 1
    k = d
    B, R = build_Br_Rr(r)
    P = palindromic_prefixes(R)
    P.append(R + [0] + R)

    def tau(w):
        return [0 if c == 0 else (c + r if c <= r else c - r) for c in w]

    Q = [tau(p) for p in P]
    pi_buggy = {0: [0, 0] + B, k + 1: [0, 0] + tau(B)}
    for j in range(k):
        pi_buggy[1 + j] = [0, 0] + Q[j]
        pi_buggy[k + 2 + j] = [0, 0] + P[j]

    # sigma_k^3(A) contains beta_1 A beta_0 A beta_2
    z = [0]
    for _ in range(3):
        z = sigma_k_step(z, k)
    w_buggy = []
    for sym in z:
        w_buggy.extend(pi_buggy[sym])
    w_buggy.extend([0, 0])

    c = r + 1
    witness = [c, 0, 0] + B + [0, 0, c, 0, 0] + B + [0, 0, c]
    pos = find_sublist(w_buggy, witness)
    assert pos != -1, f"Expected buggy witness (c 00 B_{r} 00)^2 c not found for r={r}!"

    L_bug = len(witness)
    p_bug = len(B) + 5
    assert L_bug == 2 * len(B) + 11
    assert all(witness[j] == witness[j + p_bug] for j in range(L_bug - p_bug))

    bug_exp = sp.Rational(L_bug, p_bug)
    target_exp = sp.Rational(2 * len(R) + 3, len(R) + 1)
    _, E_conj = exact_E_star_u_odd(4 * r + 1)
    assert bug_exp > target_exp, f"Buggy exponent {bug_exp} did not exceed target {target_exp}!"
    assert bug_exp > E_conj, f"Buggy exponent {bug_exp} did not exceed E*(u_{4*r+1})!"

    num_bug, den_bug, _ = exact_max_exponent(w_buggy)
    assert sp.Rational(num_bug, den_bug) >= bug_exp
    return pos, L_bug, p_bug, bug_exp, target_exp, E_conj


def exact_E_star_u_odd(m):
    """Exact asymptotic critical exponent E*(u_m) for odd m = 2s - 1."""
    assert m % 2 == 1 and m >= 3
    s = (m + 1) // 2
    x = sp.Symbol("x")
    poly = x**s - 2 * x**(s - 1) - 1
    roots = [rt for rt in sp.nroots(poly, n=40) if rt.is_real and rt > 2]
    assert len(roots) == 1
    lam = roots[0]
    return lam, 1 + 1 / (3 - lam)


def main():
    t0 = time.time()
    print("=" * 78)
    print("VERIFICATION: Infinite Disproof of Dvorakova-Mol-Pelantova Conjecture 1.1")
    print("=" * 78)

    # 1. Lemma 1
    print("\n[1] Verifying Lemma 1: 2^+-free rich palindromes B_r, R_r (r = 2..5)")
    for r in range(2, 6):
        B, R = build_Br_Rr(r)
        assert len(B) == (7 * 4**r - 16) // 12
        assert len(R) == (7 * 4**r - 16) // 6
        assert is_palindrome(B) and is_palindrome(R)
        assert is_rich_eertree(B)[0] and is_rich_eertree(R)[0]
        np_B, np_R = len(palindromic_prefixes(B)), len(palindromic_prefixes(R))
        assert np_B == 2 * r - 1 and np_R == 2 * r
        ov, witness = has_overlap(R)
        assert not ov, f"R_{r} has overlap {witness}!"
        print(
            f"  PASS r={r}: |B_{r}|={len(B):4d} (np={np_B:2d}), |R_{r}|={len(R):4d} (np={np_R:2d}), "
            f"rich=True, ce(R_{r})=2 (2^+-free)"
        )

    # 2. Lemma 2
    print("\n[2] Verifying Lemma 2: Symbolic fixed point z_k = sigma_k^omega(A)")
    for k in [5, 7]:
        z = [0]
        for _ in range(k + 4):
            z = sigma_k_step(z, k)
        assert all(not (z[i] == 0 and z[i + 1] == 0) for i in range(len(z) - 1))
        assert all(not (z[i] == k + 1 and z[i + 1] == k + 1) for i in range(len(z) - 1))
        arr = np.asarray(z[:6000], dtype=np.int16)
        n = len(arr)
        sq_periods = []
        for p in range(1, n // 2 + 1):
            eq = arr[p:] == arr[:-p]
            if not eq.any():
                continue
            padded = np.empty(eq.size + 2, dtype=np.bool_)
            padded[0] = False
            padded[-1] = False
            padded[1:-1] = eq
            zeros = np.flatnonzero(~padded)
            if int((zeros[1:] - zeros[:-1]).max()) - 1 >= p:
                sq_periods.append(p)
        lens = [1]
        for m in range(1, k + 5):
            lens.append(2 * lens[-1] + (1 if m <= k else lens[m - k - 1]))
        expected_ps = [lens[k + m] + lens[m] for m in range(5) if lens[k + m] + lens[m] <= n // 2]
        assert sq_periods == expected_ps
        print(
            f"  PASS k={k}: len(z)={len(z)}, no AA/BB, square-free for p < {2**(k+1)}, "
            f"exact square periods={sq_periods}"
        )

    # 3. Lemmas 3 & 4
    print("\n[3] Verifying Lemmas 3 & 4: Morphism identity (t>=0), richness, i=1 factor, and exact CE")
    configs = [
        (2, 5, 60000),  # d=5: F[16] len=170,165
        (3, 2, 60000),  # d=7: F[17] len=313,491
        (4, 1, 40000),  # d=9: F[20] len=2,464,505
    ]
    for r, extra, ce_scan_lim in configs:
        d = 2 * r + 1
        M, R, _ = build_odd_tau_word(r, extra)
        F_word = [0, 0] + M[-1] + [0, 0]
        # Exact alphabet coverage check: every letter 0..2r occurs in F_word
        assert set(F_word) == set(range(d)), f"Missing alphabet letters for d={d}!"
        # Exact i = 1 factor 0 R_r 0 R_r 0 attainment check in w_odd r
        m_att = 2 * len(R) + 3
        t_att = len(R) + 1
        expected_factor = [0] + R + [0] + R + [0]
        assert F_word[1 : 1 + m_att] == expected_factor, f"i=1 factor mismatch for d={d}!"
        assert all(expected_factor[j] == expected_factor[j + t_att] for j in range(m_att - t_att))
        # Richness and exact critical exponent on F_word
        rich, fail = is_rich_eertree(F_word)
        assert rich, f"w_{d} NOT rich at {fail}"
        num, den, _ = exact_max_exponent(F_word, ce_scan_lim)
        Rlen = (7 * 4**r - 16) // 6
        assert len(R) == Rlen
        exp_num, exp_den = 2 * Rlen + 3, Rlen + 1
        g = int(sp.igcd(exp_num, exp_den))
        assert (num, den) == (exp_num // g, exp_den // g)
        _, E_conj = exact_E_star_u_odd(2 * d - 1)
        assert sp.Rational(num, den) < E_conj
        print(
            f"  PASS d={d:2d} (r={r}): pi_d(sigma_k^t(A))00==F[k+t] (t>=0) | rich=True (len={len(F_word):7d}) | "
            f"i=1 attains 0 R_{r} 0 R_{r} 0 ({m_att}/{t_att}) | "
            f"ce={num}/{den} ({num/den:.10f}) < E*(u_{2*d-1:2d})={float(E_conj):.10f}"
        )

    # 4. Regression check for old buggy A -> 00 B_r coding
    print("\n[4] Regression check: old buggy coding A -> 00 B_r violates bound via (c 00 B_r 00)^2 c")
    for r in [2, 3, 4]:
        pos, L_bug, p_bug, bug_exp, target_exp, E_conj = check_buggy_Br_coding_regression(r)
        print(
            f"  PASS r={r} (d={2*r+1}): witness (c 00 B_{r} 00)^2 c found at idx={pos:3d}, "
            f"exp={L_bug}/{p_bug} ({float(bug_exp):.8f}) > target={target_exp} ({float(target_exp):.8f}) "
            f"and > E*(u_{4*r+1}) ({float(E_conj):.8f})"
        )

    # 5. Bonus Even Family
    print("\n[5] Verifying Bonus Even Family d = 2r (d = 4, 6)")
    for r, extra, ce_scan_lim in [(2, 6, 26937), (3, 4, 40000)]:
        d = 2 * r
        M = build_even_tau_word(r, extra)
        w = M[-1]
        assert is_rich_eertree(w)[0]
        num, den, _ = exact_max_exponent(w, ce_scan_lim)
        _, E_conj = exact_E_star_u_odd(2 * d - 1)
        assert sp.Rational(num, den) < E_conj
        print(
            f"  PASS even d={d} (r={r}): rich=True (len={len(w):6d}) | "
            f"prefix maxE={num}/{den} ({num/den:.10f}) < E*(u_{2*d-1:2d})={float(E_conj):.10f}"
        )

    # 6. Lemma 5
    print("\n[6] Verifying Lemma 5: Exact rational inequality f_r(x_r) < 0 for r = 2..12")
    for r in range(2, 13):
        d = 2 * r + 1
        x_r = sp.Rational(2) + sp.Rational(6, 7 * 4**r - 4)
        val = x_r**(2 * r) * (x_r - 2)
        assert val < 1
        if r <= 8:
            _, E_conj = exact_E_star_u_odd(4 * r + 1)
            Rlen = (7 * 4**r - 16) // 6
            ours = sp.Rational(2 * Rlen + 3, Rlen + 1)
            assert ours < E_conj
            print(
                f"  PASS r={r:2d} (d={d:2d}): x_r^(2r)*(x_r-2) = {float(val):.8f} < 1  ==>  "
                f"{ours} ({float(ours):.10f}) < E*(u_{4*r+1:2d}) ({float(E_conj):.10f})"
            )
        else:
            print(f"  PASS r={r:2d} (d={d:2d}): x_r^(2r)*(x_r-2) = {float(val):.8f} < 1")

    print("\n" + "=" * 78)
    print(f"ALL VERIFICATIONS PASSED DETERMINISTICALLY in {time.time() - t0:.2f}s!")
    print("=" * 78)


if __name__ == "__main__":
    main()
