"""
Layer 2: Independent 50-digit arbitrary-precision verification (mpmath) for:
  Resolution of Nikiforov's Section 4 Schatten p-Norm Conjectures (p > 2).
Prints HP_ALL_PASS on complete success.
"""

import mpmath as mp

mp.mp.dps = 55  # >= 50 decimal digits working precision


def L_stanley(m):
    return (mp.sqrt(8 * mp.mpf(m) + 1) - 1) / 2


def verify_hp_conjecture_428():
    print('[HP 1/4] Checking Conjecture 4.28 bounds at 55-digit precision...')
    # Weighted AM-GM constant: (5/3)^(3/5) * (15/2)^(2/5) > 3
    c_amgm = (mp.mpf(5) / 3) ** (mp.mpf(3) / 5) * (mp.mpf(15) / 2) ** (mp.mpf(2) / 5)
    assert c_amgm > 3 + mp.mpf('0.04')

    # Verify (1 + L(mbar))^(5/3) <= sqrt(N^2 - 2*mbar) for N = 6..120 and exact small N
    for N in range(6, 121):
        mbar = (N - 1) // 2
        C = 1 + L_stanley(mbar)
        A = mp.sqrt(mp.mpf(N * N - 2 * mbar))
        assert C ** (mp.mpf(5) / 3) < A, f'Failed at N={N}'

    # Small N = 4, 5, 6 with exact spectral radii of Gbar (1 for mbar=1, sqrt(2) for mbar=2)
    for N, mbar, lam_bar in [(4, 1, mp.mpf(1)), (5, 1, mp.mpf(1)), (5, 2, mp.sqrt(2)), (6, 1, mp.mpf(1)), (6, 2, mp.sqrt(2))]:
        C = 1 + lam_bar
        A = mp.sqrt(mp.mpf(N * N - 2 * mbar))
        assert C ** (mp.mpf(5) / 3) < A

    # K_4 - e direct check at 55 dps across p in (2, 20)
    a = (mp.sqrt(17) + 1) / 2
    b = (mp.sqrt(17) - 1) / 2
    assert abs(a * a + b * b - 9) < mp.mpf('1e-50')
    for p_str in ['2.0001', '2.5', '3', '4', '5.5', '10', '20']:
        p = mp.mpf(p_str)
        assert a ** p + b ** p + 1 < mp.mpf(3) ** p + 3
    print('  HP PASS: Conjecture 4.28.')


def _bisect_root(f, lo, hi, iters=200):
    lo = mp.mpf(lo)
    hi = mp.mpf(hi)
    flo = f(lo)
    fhi = f(hi)
    assert flo < 0 and fhi > 0, f'Bad bracket: f({lo})={flo}, f({hi})={fhi}'
    for _ in range(iters):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def verify_hp_conjecture_427():
    print('[HP 2/4] Checking Conjecture 4.27 refutations (2<=m<=17) & threshold (m>=18)...')
    # Verify exact crossings p_*(m) for m = 2..17 and strict violation at p = (2 + p_*)/2
    for m in range(2, 18):
        Lm = L_stanley(m)
        f = lambda p: Lm ** p + Lm - 2 * (mp.mpf(m) ** (p / 2))
        deriv = Lm * Lm * mp.log(Lm) - mp.mpf(m) * mp.log(mp.mpf(m))
        assert deriv < -mp.mpf('0.1'), f'm={m}: deriv={deriv}'
        pstar = _bisect_root(f, '2.001', '7.0')
        assert pstar > 2
        pmid = (2 + pstar) / 2
        assert f(pmid) < 0, f'm={m}: expected f(pmid) < 0'
        assert f(pstar + mp.mpf('0.1')) > 0

    # Exact values: m=3 => p_*(3) = 4
    L3 = L_stanley(3)
    assert abs(L3 - 2) < mp.mpf('1e-50')
    assert abs(L3 ** 4 + L3 - 2 * mp.mpf(3) ** 2) < mp.mpf('1e-50')

    # m=2 at p=4, p=5; m=4 at p=3
    L2 = L_stanley(2)
    assert 2 * mp.mpf(2) ** 2 > L2 ** 4 + L2 + mp.mpf('0.49')
    assert 2 * mp.mpf(2) ** (mp.mpf(5) / 2) > L2 ** 5 + L2 + mp.mpf('0.46')
    L4 = L_stanley(4)
    assert 2 * mp.mpf(4) ** (mp.mpf(3) / 2) > L4 ** 3 + L4 + mp.mpf('0.27')

    # m >= 18: L(m)^2 ln L(m) > m ln m
    for m in [18, 19, 20, 21, 50, 100, 1000]:
        Lm = L_stanley(m)
        assert Lm * Lm * mp.log(Lm) > mp.mpf(m) * mp.log(mp.mpf(m))

    # Non-bipartite K_{1,1,2} at m=5
    a = (mp.sqrt(17) + 1) / 2
    b = (mp.sqrt(17) - 1) / 2
    L5 = L_stanley(5)
    assert a ** 2 * mp.log(a) + b ** 2 * mp.log(b) > L5 ** 2 * mp.log(L5) + mp.mpf('0.005')
    print('  HP PASS: Conjecture 4.27.')


def _turan_sv_hp(r, n):
    q, rem = divmod(n, r)
    a = mp.mpf(q + 1)
    b = mp.mpf(q)
    if rem == 0:
        return [mp.mpf((r - 1) * q)] + [mp.mpf(q)] * (r - 1)
    tr = (rem - 1) * a + (r - 1 - rem) * b
    disc = mp.sqrt(tr * tr + 4 * (r - 1) * a * b)
    l1 = (tr + disc) / 2
    l2 = (disc - tr) / 2
    return [l1, l2] + [a] * (rem - 1) + [b] * (r - 1 - rem)


def verify_hp_conjecture_442():
    print('[HP 3/4] Checking Conjecture 4.42 counterexamples (r=3, 4, 5) at 55-digit precision...')
    # r = 3: S_3(T_3(n)) for n = 3..25 at p = 2.5, 3.0, 3.9, 4.0
    for n in range(3, 26):
        q, rem = divmod(n, 3)
        parts = [q + (1 if i < rem else 0) for i in range(3)]
        e = mp.mpf(parts[0] * parts[1] + parts[1] * parts[2] + parts[2] * parts[0])
        svT = _turan_sv_hp(3, n)
        for p_str in ['2.1', '2.5', '3.0', '3.9']:
            p = mp.mpf(p_str)
            vS = 2 * (e ** (p / 2))
            vT = mp.fsum(s ** p for s in svT)
            assert vS > vT
        # Exact equality at p = 4
        assert abs(2 * e * e - mp.fsum(s ** 4 for s in svT)) < mp.mpf('1e-45')

    # r = 4: Complex B_4(T_4(n)) and real S_4(T_4(n)) for n = 4..30
    w = mp.exp(2j * mp.pi / 3)
    B4 = mp.matrix([
        [0, 1, 1, 1],
        [-1, 0, w ** 2, -w],
        [-1, -w ** 2, 0, 1],
        [-1, w, -1, 0],
    ])
    _, svB4, _ = mp.svd_c(B4)
    assert abs(svB4[0] - mp.sqrt(6)) < mp.mpf('1e-50')
    assert abs(svB4[1] - mp.sqrt(6)) < mp.mpf('1e-50')
    assert abs(svB4[2]) < mp.mpf('1e-50')
    assert abs(svB4[3]) < mp.mpf('1e-50')

    S4 = mp.matrix([
        [0, 1, 1, 1],
        [-1, 0, 1, 1],
        [-1, -1, 0, 1],
        [-1, -1, -1, 0],
    ])
    _, svS4, _ = mp.svd_r(S4)
    assert abs(svS4[0] - (mp.sqrt(2) + 1)) < mp.mpf('1e-50')
    assert abs(svS4[2] - (mp.sqrt(2) - 1)) < mp.mpf('1e-50')

    # Verify crossing p_* for B_4 vs K_4 and S_4 vs K_4
    pB4 = _bisect_root(lambda p: mp.mpf(3) ** p + 3 - 2 * mp.mpf(6) ** (p / 2), '2.1', '4.0')
    assert mp.mpf('2.73627') < pB4 < mp.mpf('2.73628')
    pS4 = _bisect_root(
        lambda p: mp.mpf(3) ** p + 3 - 2 * ((mp.sqrt(2) + 1) ** p + (mp.sqrt(2) - 1) ** p),
        '2.01',
        '3.0',
    )
    assert mp.mpf('2.09981') < pS4 < mp.mpf('2.09982')

    for n in range(4, 31):
        q, rem = divmod(n, 4)
        parts = [mp.mpf(q + (1 if i < rem else 0)) for i in range(4)]
        e = mp.fsum(parts[i] * parts[j] for i in range(4) for j in range(i + 1, 4))
        svT = _turan_sv_hp(4, n)
        dT = mp.fsum(s * s * mp.log(s) for s in svT)
        # B4
        assert e * mp.log(e) > dT
        # S4
        T2 = parts[0] * parts[1] * parts[2] * parts[3]
        disc = mp.sqrt(e * e - 4 * T2)
        u1, u2 = (e + disc) / 2, (e - disc) / 2
        assert u1 * mp.log(u1) + u2 * mp.log(u2) > dT

    # r = 5: Complex 12th-root-of-unity A_5
    z = mp.exp(1j * mp.pi / 6)
    P5 = [
        [0,  6,  1,  1,  6],
        [0,  0,  6, -2,  1],
        [-5, 0,  0,  6, -2],
        [-5, 4,  0,  0,  6],
        [0, -5,  4,  0,  0],
    ]
    A5 = mp.matrix(5, 5)
    for i in range(5):
        for j in range(5):
            if i != j:
                A5[i, j] = z ** P5[i][j]
    _, svA5, _ = mp.svd_c(A5)
    s1_exact = mp.sqrt(5 + mp.sqrt(13 + 6 * mp.sqrt(3)))
    s2_exact = mp.sqrt(5 - mp.sqrt(13 + 6 * mp.sqrt(3)))
    assert abs(svA5[0] - s1_exact) < mp.mpf('1e-50')
    assert abs(svA5[1] - s1_exact) < mp.mpf('1e-50')
    assert abs(svA5[2] - s2_exact) < mp.mpf('1e-50')
    assert abs(svA5[3] - s2_exact) < mp.mpf('1e-50')
    assert abs(svA5[4]) < mp.mpf('1e-50')

    pA5 = _bisect_root(
        lambda p: mp.mpf(4) ** p + 4 - 2 * (s1_exact ** p + s2_exact ** p),
        '2.001',
        '2.1',
    )
    assert mp.mpf('2.00444') < pA5 < mp.mpf('2.00445')

    c_pf = 4 - 2 * mp.sqrt(3)
    order5 = [0, 1, 4, 2, 3]
    for n in range(5, 41):
        q, rem = divmod(n, 5)
        parts = [mp.mpf(q)] * 5
        for k in range(rem):
            parts[order5[k]] += 1
        T1 = mp.fsum(parts[i] * parts[j] for i in range(5) for j in range(i + 1, 5))
        T2 = c_pf * parts[2] * parts[3] * (parts[0] * parts[1] + parts[1] * parts[4] + parts[4] * parts[0])
        disc = mp.sqrt(T1 * T1 - 4 * T2)
        u1, u2 = (T1 + disc) / 2, (T1 - disc) / 2
        dA = u1 * mp.log(u1) + u2 * mp.log(u2)
        svT = _turan_sv_hp(5, n)
        dT = mp.fsum(s * s * mp.log(s) for s in svT)
        assert dA > dT, f'A5 failed at n={n}'
        # Also verify actual Schatten p-norm beats T_5(n) at p = 2.002!
        p_test = mp.mpf('2.002')
        vA = 2 * (u1 ** (p_test / 2) + u2 ** (p_test / 2))
        vT = mp.fsum(s ** p_test for s in svT)
        assert vA > vT, f'A5 norm at p=2.002 failed at n={n}'

    print('  HP PASS: Conjecture 4.42.')


def verify_hp_conjecture_448():
    print('[HP 4/4] Checking Conjecture 4.48 traces & weak-majorization counterexample...')
    def eigs_cm(parts):
        r = len(parts)
        Q = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                if i != j:
                    Q[i, j] = mp.sqrt(mp.mpf(parts[i]) * mp.mpf(parts[j]))
        ev = mp.eigsy(Q, eigvals_only=True)
        return sorted([abs(x) for x in ev], reverse=True)

    s1 = eigs_cm([15, 13, 9])
    s2 = eigs_cm([14, 13, 10])
    # Top-2 squared sum strictly decreases under Robin Hood transfer!
    assert s1[0] ** 2 + s1[1] ** 2 > s2[0] ** 2 + s2[1] ** 2 + mp.mpf('4.6')
    # Yet Schatten p-norm strictly increases for every tested p >= 2!
    for p_str in ['2.0', '2.01', '2.5', '3.0', '4.0', '6.0']:
        p = mp.mpf(p_str)
        assert mp.fsum(x ** p for x in s2) > mp.fsum(x ** p for x in s1)
    print('  HP PASS: Conjecture 4.48.')


def main():
    verify_hp_conjecture_428()
    verify_hp_conjecture_427()
    verify_hp_conjecture_442()
    verify_hp_conjecture_448()
    print('HP_ALL_PASS')


if __name__ == '__main__':
    main()
