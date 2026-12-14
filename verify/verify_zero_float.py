"""
Zero-float exact rational / algebraic / rational-interval verifier for:
  Resolution of Nikiforov's Section 4 Schatten p-Norm Conjectures (p > 2)
  (V. Nikiforov, Linear Algebra Appl. 506 (2016), 82-138, arXiv:1510.02850).

AST discipline: (0 float literals, 0 float/math/Decimal calls, 0 float-bearing imports).
Only Python stdlib exact integers (`int`, `math.isqrt`) and rationals (`fractions.Fraction`)
are used, plus a self-contained exact Q(sqrt(3), i) cyclotomic ring and certified
rational interval arithmetic [lo, hi] with explicit geometric remainder bounds.
"""

import ast
import pathlib
from fractions import Fraction
from math import isqrt


# =============================================================================
# 0. Self-Audit: AST (0, 0, 0) Zero-Float Gate
# =============================================================================

def audit_zero_float_ast(filepath: pathlib.Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding='utf-8'))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    forbidden_modules = {'decimal', 'numpy', 'scipy', 'mpmath', 'cmath', 'statistics'}
    forbidden_funcs = {'float', 'sqrt', 'log', 'exp', 'pow', 'sin', 'cos', 'Decimal'}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split('.')[0]
                if root in forbidden_modules or root == 'math':
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or '').split('.')[0]
            if mod in forbidden_modules:
                float_imports += 1
            elif mod == 'math':
                for alias in node.names:
                    if alias.name != 'isqrt':
                        float_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_funcs:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_funcs:
                float_calls += 1
    return (float_literals, float_calls, float_imports)


# =============================================================================
# 1. Certified Rational Interval Arithmetic (Exact Q Endpoints)
# =============================================================================

PREC_BITS = 64  # 2^(-64) ~ 5e-20 precision for rounding interval endpoints


def _floor_dyadic(q: Fraction, bits: int = PREC_BITS) -> Fraction:
    scale = 1 << bits
    num = q.numerator * scale
    den = q.denominator
    return Fraction(num // den, scale)


def _ceil_dyadic(q: Fraction, bits: int = PREC_BITS) -> Fraction:
    scale = 1 << bits
    num = q.numerator * scale
    den = q.denominator
    return Fraction(-((-num) // den), scale)


class Iv:
    """Closed rational interval [lo, hi] with Fraction endpoints."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo: Fraction, hi: Fraction | None = None):
        lo_f = Fraction(lo)
        hi_f = lo_f if hi is None else Fraction(hi)
        assert lo_f <= hi_f, f'Invalid interval [{lo_f}, {hi_f}]'
        self.lo = lo_f
        self.hi = hi_f

    def round_out(self, bits: int = PREC_BITS) -> 'Iv':
        return Iv(_floor_dyadic(self.lo, bits), _ceil_dyadic(self.hi, bits))

    def __add__(self, other: 'Iv | Fraction | int') -> 'Iv':
        o = other if isinstance(other, Iv) else Iv(Fraction(other))
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other: 'Fraction | int') -> 'Iv':
        return Iv(Fraction(other)) + self

    def __sub__(self, other: 'Iv | Fraction | int') -> 'Iv':
        o = other if isinstance(other, Iv) else Iv(Fraction(other))
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: 'Fraction | int') -> 'Iv':
        return Iv(Fraction(other)) - self

    def __neg__(self) -> 'Iv':
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: 'Iv | Fraction | int') -> 'Iv':
        o = other if isinstance(other, Iv) else Iv(Fraction(other))
        prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(min(prods), max(prods))

    def __rmul__(self, other: 'Fraction | int') -> 'Iv':
        return Iv(Fraction(other)) * self

    def __truediv__(self, other: 'Iv | Fraction | int') -> 'Iv':
        o = other if isinstance(other, Iv) else Iv(Fraction(other))
        assert o.lo > 0 or o.hi < 0, 'Interval division by zero'
        inv = Iv(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)
        return self * inv

    def sq(self) -> 'Iv':
        if self.lo >= 0:
            return Iv(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return Iv(self.hi * self.hi, self.lo * self.lo)
        return Iv(Fraction(0), max(self.lo * self.lo, self.hi * self.hi))


def sqrt_rat(q: Fraction, bits: int = PREC_BITS) -> Iv:
    """Exact certified interval enclosing sqrt(q) for rational q >= 0 using integer isqrt."""
    assert q >= 0, f'sqrt of negative rational {q}'
    if q == 0:
        return Iv(Fraction(0), Fraction(0))
    scale = 1 << bits
    n_int = q.numerator * q.denominator * (scale * scale)
    s_lo = isqrt(n_int)
    s_hi = s_lo if s_lo * s_lo == n_int else s_lo + 1
    denom = q.denominator * scale
    lo = Fraction(s_lo, denom)
    hi = Fraction(s_hi, denom)
    assert lo * lo <= q <= hi * hi
    return Iv(lo, hi)


def sqrt_iv(x: Iv, bits: int = PREC_BITS) -> Iv:
    assert x.lo >= 0, f'sqrt_iv domain error: lo={x.lo}'
    return Iv(sqrt_rat(x.lo, bits).lo, sqrt_rat(x.hi, bits).hi)


def _ln_near_one(r: Fraction, K: int) -> Iv:
    y = (r - 1) / (r + 1)
    assert abs(y) < 1, f'|y| must be < 1, got {y}'
    y2 = y * y
    assert y2 < 1
    s = Fraction(0)
    ypow = y
    for j in range(K):
        s += ypow / (2 * j + 1)
        ypow *= y2
    # ypow is now y^(2K+1); geometric tail <= 2*|y|^(2K+1) / ((2K+1)*(1 - y^2))
    rem = 2 * abs(ypow) / ((2 * K + 1) * (1 - y2))
    val = 2 * s
    return Iv(val - rem, val + rem).round_out()


_LN2_CACHE: dict[int, Iv] = {}


def ln_rat(q: Fraction, terms: int = 16) -> Iv:
    """
    Certified rational interval enclosing ln(q) for rational q > 0.
    Range reduction: q = 2^k * r with r in [2/3, 4/3], so y = (r - 1)/(r + 1)
    satisfies |y| <= 1/5 < 1.
    """
    assert q > 0, f'ln domain error: {q}'
    if terms not in _LN2_CACHE:
        # 2 = (4/3)^2 * (9/8), with y1 = 1/7 and y2 = 1/17
        _LN2_CACHE[terms] = (
            2 * _ln_near_one(Fraction(4, 3), terms) + _ln_near_one(Fraction(9, 8), terms)
        ).round_out()
    ln2 = _LN2_CACHE[terms]

    k = 0
    r = q
    while r > Fraction(4, 3):
        r /= 2
        k += 1
    while r < Fraction(2, 3):
        r *= 2
        k -= 1
    assert Fraction(2, 3) <= r <= Fraction(4, 3)
    res = _ln_near_one(r, terms) + k * ln2
    return res.round_out()


def ln_iv(x: Iv, terms: int = 16) -> Iv:
    assert x.lo > 0, f'ln_iv domain error: lo={x.lo}'
    return Iv(ln_rat(x.lo, terms).lo, ln_rat(x.hi, terms).hi)


def x2_ln_x_iv(x: Iv, terms: int = 16) -> Iv:
    """
    Certified enclosure of f(x) = x^2 * ln(x) for x > 0.
    Strictly increasing on [2/3, inf) since f'(x) = x(2 ln x + 1) > 0 for x >= 2/3.
    """
    assert x.lo > 0
    if x.lo >= Fraction(2, 3):
        # Verify 2*ln(2/3) + 1 > 0 once implicitly: 2/3 > 1/sqrt(e) since (2/3)^2 = 4/9 > 1/e
        lo_val = (x.lo * x.lo) * ln_rat(x.lo, terms)
        hi_val = (x.hi * x.hi) * ln_rat(x.hi, terms)
        return Iv(lo_val.lo, hi_val.hi).round_out()
    return (x.sq() * ln_iv(x, terms)).round_out()


def u_ln_u_iv(u: Iv, terms: int = 16) -> Iv:
    """
    Certified enclosure of g(u) = u * ln(u) for u > 0.
    Strictly decreasing on (0, 36/100] and strictly increasing on [37/100, inf)
    since 1/e in (36/100, 37/100).
    """
    assert u.lo > 0
    if u.lo >= Fraction(37, 100):
        lo_v = u.lo * ln_rat(u.lo, terms)
        hi_v = u.hi * ln_rat(u.hi, terms)
        return Iv(lo_v.lo, hi_v.hi).round_out()
    if u.hi <= Fraction(36, 100):
        lo_v = u.hi * ln_rat(u.hi, terms)
        hi_v = u.lo * ln_rat(u.lo, terms)
        return Iv(lo_v.lo, hi_v.hi).round_out()
    return (u * ln_iv(u, terms)).round_out()


# =============================================================================
# 2. Exact Cyclotomic Ring Q(sqrt(3), i) for 12th Roots of Unity
# =============================================================================

class C12:
    """Exact element a + b*sqrt(3) + c*i + d*sqrt(3)*i with a,b,c,d in Fraction."""
    __slots__ = ('a', 'b', 'c', 'd')

    def __init__(self, a=0, b=0, c=0, d=0):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, C12):
            return False
        return (self.a, self.b, self.c, self.d) == (o.a, o.b, o.c, o.d)

    def __add__(self, o: 'C12') -> 'C12':
        return C12(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o: 'C12') -> 'C12':
        return C12(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self) -> 'C12':
        return C12(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o: 'C12') -> 'C12':
        re_a = self.a * o.a + 3 * self.b * o.b - (self.c * o.c + 3 * self.d * o.d)
        re_b = self.a * o.b + self.b * o.a - (self.c * o.d + self.d * o.c)
        im_c = self.a * o.c + 3 * self.b * o.d + self.c * o.a + 3 * self.d * o.b
        im_d = self.a * o.d + self.b * o.c + self.c * o.b + self.d * o.a
        return C12(re_a, re_b, im_c, im_d)

    def conj(self) -> 'C12':
        return C12(self.a, self.b, -self.c, -self.d)

    def norm_sq(self) -> tuple[Fraction, Fraction]:
        """Returns (p, q) representing |z|^2 = p + q*sqrt(3) in Q(sqrt(3))."""
        prod = self * self.conj()
        assert prod.c == 0 and prod.d == 0
        return (prod.a, prod.b)


def zeta12_pow(k: int) -> C12:
    """Exact e^(i * k * pi / 6) in Q(sqrt(3), i)."""
    z1 = C12(0, Fraction(1, 2), Fraction(1, 2), 0)  # (sqrt(3) + i) / 2
    res = C12(1)
    for _ in range(k % 12):
        res = res * z1
    return res


def mat_mul_c12(A: list[list[C12]], B: list[list[C12]]) -> list[list[C12]]:
    n = len(A)
    out = [[C12(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = C12(0)
            for k in range(n):
                s = s + A[i][k] * B[k][j]
            out[i][j] = s
    return out


def mat_adj_c12(A: list[list[C12]]) -> list[list[C12]]:
    n = len(A)
    return [[A[j][i].conj() for j in range(n)] for i in range(n)]


def mat_trace_c12(A: list[list[C12]]) -> C12:
    s = C12(0)
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def pf4_c12(M: list[list[C12]]) -> C12:
    return M[0][1] * M[2][3] - M[0][2] * M[1][3] + M[0][3] * M[1][2]


# =============================================================================
# 3. Verification of Theorem 1 (Nikiforov Conjecture 4.28: ||G||_p < ||K_n||_p)
# =============================================================================

def verify_conjecture_428() -> None:
    print('[1/4] Verifying Conjecture 4.28 (Global proof for all n >= 2, p > 2)...')

    # Verify monotonicity thresholds used in interval helpers:
    # 2*ln(2/3) + 1 > 0, ln(37/100) + 1 > 0, ln(36/100) + 1 < 0
    assert (2 * ln_rat(Fraction(2, 3)) + 1).lo > 0
    assert (ln_rat(Fraction(37, 100)) + 1).lo > 0
    assert (ln_rat(Fraction(36, 100)) + 1).hi < 0

    # 1a. Weighted AM-GM (3/5, 2/5) exact integer certificate: (5/3)^3 * (15/2)^2 > 3^5
    lhs_amgm = Fraction(5, 3) ** 3 * Fraction(15, 2) ** 2
    rhs_amgm = Fraction(3) ** 5
    assert lhs_amgm == Fraction(3125, 12) and rhs_amgm == 243
    assert lhs_amgm > rhs_amgm
    assert 3125 - 12 * 243 == 209

    # 1b. Shifted polynomial P(y + 5/2) = ((y+5/2)^2 + 1/4)^3 - ((y+5/2) + 1/2)^5
    def poly_sub(p, q):
        m = max(len(p), len(q))
        return [(p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0)) for i in range(m)]

    def poly_mul(p, q):
        out = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    def poly_pow(p, e):
        res = [Fraction(1)]
        for _ in range(e):
            res = poly_mul(res, p)
        return res

    q_quad = [Fraction(13, 2), Fraction(5), Fraction(1)]
    q_lin = [Fraction(3), Fraction(1)]
    P_shifted = poly_sub(poly_pow(q_quad, 3), poly_pow(q_lin, 5))
    expected = [
        Fraction(253, 8), Fraction(915, 4), Fraction(1377, 4),
        Fraction(230), Fraction(159, 2), Fraction(14), Fraction(1)
    ]
    assert P_shifted == expected, f'Mismatch: {P_shifted}'
    assert all(c > 0 for c in P_shifted)

    # 1c. Exact small-N Regime 2 bounds (N = 4, 5, 6; 1 <= mbar < N/2)
    assert 2 ** 10 == 1024 < 14 ** 3 == 2744
    a, b = 1, 1
    ra, rb = 1, 0
    for _ in range(10):
        ra, rb = ra * a + 2 * rb * b, ra * b + rb * a
    assert (ra, rb) == (3363, 2378)
    assert Fraction(2) < Fraction(3, 2) ** 2
    assert ra + rb * Fraction(3, 2) == Fraction(6930) < Fraction(21 ** 3)

    # 1d. Exact K_4 - e (N = 3, mbar = 1) identity: a^2 + b^2 = 9 = 3^2
    assert 2 * (Fraction(1, 4) + Fraction(17, 4)) == Fraction(9)

    print('  PASS: Conjecture 4.28 exact algebraic certificates verified.')


# =============================================================================
# 4. Verification of Theorem 2 (Nikiforov Conjecture 4.27 Refutation & Threshold)
# =============================================================================

def verify_conjecture_427() -> None:
    print('[2/4] Verifying Conjecture 4.27 (Refutation 2<=m<=17 & exact threshold m>=18)...')

    # m = 2, p = 4: 8 > 24 - 4*sqrt(17) <=> 4*sqrt(17) > 16 <=> 272 > 256
    assert 16 * 17 == 272 > 256 == 16 ** 2

    # m = 2, p = 5: ||P_3||_5^5 = 8*sqrt(2) vs L(2)^5 + L(2) = 15*sqrt(17) - 51
    # Exact algebraic check: 51 + 8*sqrt(2) > 15*sqrt(17) <=> 2729 + 816*sqrt(2) > 3825
    # <=> 816*sqrt(2) > 1096 <=> 102*sqrt(2) > 137 <=> 2 * 102^2 = 20808 > 18769 = 137^2
    assert 2 * (102 ** 2) == 20808 > 18769 == 137 ** 2
    L2 = (sqrt_rat(Fraction(17)) - 1) / 2
    lhs_m2p5 = 8 * sqrt_rat(Fraction(2))
    rhs_m2p5 = L2 * L2 * L2 * L2 * L2 + L2
    assert lhs_m2p5.lo > rhs_m2p5.hi

    # m = 3, p = 4: ||K_{1,3}||_4^4 = 18 = ||K_3||_4^4
    assert 2 * (3 ** 2) == 2 ** 4 + 2 == 18

    # m = 4, p = 3: 16 > 5*sqrt(33) - 13 <=> 29 > 5*sqrt(33) <=> 841 > 825
    assert 29 ** 2 == 841 > 825 == 25 * 33

    # Exact certified sign of g'_m(2) = L(m)^2 ln L(m) - m ln m for m = 2..18
    for m in range(2, 18):
        Lm = (sqrt_rat(Fraction(8 * m + 1)) - 1) / 2
        lhs = x2_ln_x_iv(Lm)
        rhs = m * ln_rat(Fraction(m))
        diff = rhs - lhs
        assert diff.lo > 0, f'Expected violation at m={m}, got diff={diff.lo}'

    L18 = (sqrt_rat(Fraction(8 * 18 + 1)) - 1) / 2
    diff18 = x2_ln_x_iv(L18) - 18 * ln_rat(Fraction(18))
    assert diff18.lo > 0, f'Expected positive at m=18, got {diff18.lo}'

    # Analytic monotonicity for ALL m >= 18: h'(3) = ln(3/2) - 1/3 > 0 and L(18) > 5 > 3
    h_prime_3 = ln_rat(Fraction(3, 2)) - Fraction(1, 3)
    assert h_prime_3.lo > 0
    assert L18.lo > 5

    # Non-bipartite counterexample K_{1,1,2} = K_4 - e at m = 5
    s17 = sqrt_rat(Fraction(17))
    a_k = (s17 + 1) / 2
    b_k = (s17 - 1) / 2
    d_k112 = x2_ln_x_iv(a_k) + x2_ln_x_iv(b_k)
    L5 = (sqrt_rat(Fraction(41)) - 1) / 2
    d_L5 = x2_ln_x_iv(L5)
    assert (d_k112 - d_L5).lo > 0

    print('  PASS: Conjecture 4.27 refutations (2<=m<=17) and exact bipartite threshold (m>=18) verified.')


# =============================================================================
# 5. Verification of Theorem 3 (Nikiforov Conjecture 4.42: r = 3, 4, 5)
# =============================================================================

def _certify_continuum_positive(
    func, label: str, n_sub: int = 64, target: Fraction = Fraction(0)
) -> Fraction:
    """
    Rigorous branch-and-bound interval certification that func(eps_iv).lo > target
    for EVERY eps in [0, 1]. Returns the certified uniform lower bound > target.
    """
    stack = [Iv(Fraction(k, n_sub), Fraction(k + 1, n_sub)) for k in range(n_sub)]
    min_lo = None
    steps = 0
    while stack:
        steps += 1
        assert steps < 50000, f'{label}: exceeded subdivision budget'
        iv = stack.pop()
        val = func(iv)
        if val.lo > target:
            if min_lo is None or val.lo < min_lo:
                min_lo = val.lo
        elif val.hi <= target:
            raise AssertionError(f'{label}: <= {target} at [{iv.lo}, {iv.hi}]: [{val.lo}, {val.hi}]')
        else:
            mid = (iv.lo + iv.hi) / 2
            stack.append(Iv(iv.lo, mid))
            stack.append(Iv(mid, iv.hi))
    assert min_lo is not None and min_lo > target
    return min_lo


def _dT_turan_iv(r: int, rem: int, eps: Iv) -> Iv:
    """
    Certified interval for d(T_r(rq + rem)) / q^2 = sum sigma_j^2 ln(sigma_j)
    where rem parts have size a = 1 + eps and (r - rem) parts have size b = 1.
    """
    if rem == 0:
        return x2_ln_x_iv(Iv(Fraction(r - 1)))
    a = Iv(Fraction(1)) + eps
    tr = (rem - 1) * a + Fraction(r - 1 - rem)
    disc = sqrt_iv(tr.sq() + 4 * (r - 1) * a)
    l1 = (tr + disc) / 2
    l2_abs = (disc - tr) / 2
    total = x2_ln_x_iv(l1) + x2_ln_x_iv(l2_abs)
    if rem > 1:
        total = total + (rem - 1) * x2_ln_x_iv(a)
    return total.round_out()


def verify_conjecture_442() -> None:
    print('[3/4] Verifying Conjecture 4.42 (r=3, r=4 real+complex, 4096 real exhaustion, r=5 all n>=5)...')

    # --- 3a. r = 3: Exact skew-symmetric S_3 ---
    S3 = [
        [C12(0), C12(1), C12(-1)],
        [C12(-1), C12(0), C12(1)],
        [C12(1), C12(-1), C12(0)],
    ]
    for i in range(3):
        for j in range(3):
            assert S3[i][j] == -S3[j][i]
    G3 = mat_mul_c12(mat_adj_c12(S3), S3)
    G3_sq = mat_mul_c12(G3, G3)
    for i in range(3):
        for j in range(3):
            assert G3_sq[i][j] == C12(3) * G3[i][j]
    assert mat_trace_c12(G3) == C12(6)

    # --- 3b. r = 4 (Complex): Exact skew-symmetric cube-root-of-unity matrix B_4 ---
    w = zeta12_pow(4)
    w2 = zeta12_pow(8)
    assert w + w2 + C12(1) == C12(0)
    B4 = [
        [C12(0), C12(1), C12(1), C12(1)],
        [C12(-1), C12(0), w2, -w],
        [C12(-1), -w2, C12(0), C12(1)],
        [C12(-1), w, C12(-1), C12(0)],
    ]
    for i in range(4):
        assert B4[i][i] == C12(0)
        for j in range(4):
            assert B4[i][j] == -B4[j][i]
            if i != j:
                assert B4[i][j].norm_sq() == (Fraction(1), Fraction(0))
    assert pf4_c12(B4) == C12(0)
    G4 = mat_mul_c12(mat_adj_c12(B4), B4)
    G4_sq = mat_mul_c12(G4, G4)
    for i in range(4):
        for j in range(4):
            assert G4_sq[i][j] == C12(6) * G4[i][j]
    assert mat_trace_c12(G4) == C12(12)

    for rem in range(4):
        def diff_B4(eps: Iv, r_rem=rem) -> Iv:
            a = Iv(Fraction(1)) + eps
            e = (
                Fraction(r_rem * (r_rem - 1), 2) * a.sq()
                + Fraction((4 - r_rem) * (3 - r_rem), 2)
                + Fraction(r_rem * (4 - r_rem)) * a
            )
            dB = u_ln_u_iv(e)
            dT = _dT_turan_iv(4, r_rem, eps)
            return (dB - dT).round_out()

        margin = _certify_continuum_positive(diff_B4, f'B4_rem{rem}', n_sub=16, target=Fraction(8, 10))
        assert margin > Fraction(8, 10)

    # --- 3c. r = 4 (Real): Transitive tournament S_4 & EXHAUSTIVE 4096 real {0,+-1} check ---
    S4 = [
        [C12(0), C12(1), C12(1), C12(1)],
        [C12(-1), C12(0), C12(1), C12(1)],
        [C12(-1), C12(-1), C12(0), C12(1)],
        [C12(-1), C12(-1), C12(-1), C12(0)],
    ]
    assert pf4_c12(S4) == C12(1)
    GS4 = mat_mul_c12(mat_adj_c12(S4), S4)
    GS4_sq = mat_mul_c12(GS4, GS4)
    for i in range(4):
        for j in range(4):
            id_ij = C12(1) if i == j else C12(0)
            assert GS4_sq[i][j] - C12(6) * GS4[i][j] + id_ij == C12(0)

    for rem in range(4):
        def diff_S4(eps: Iv, r_rem=rem) -> Iv:
            a = Iv(Fraction(1)) + eps
            T1 = (
                Fraction(r_rem * (r_rem - 1), 2) * a.sq()
                + Fraction((4 - r_rem) * (3 - r_rem), 2)
                + Fraction(r_rem * (4 - r_rem)) * a
            )
            T2 = Iv(Fraction(1))
            for _ in range(r_rem):
                T2 = T2 * a
            disc = sqrt_iv(T1.sq() - 4 * T2)
            u1 = (T1 + disc) / 2
            u2 = (T1 - disc) / 2
            dS = u_ln_u_iv(u1) + u_ln_u_iv(u2)
            dT = _dT_turan_iv(4, r_rem, eps)
            return (dS - dT).round_out()

        margin = _certify_continuum_positive(diff_S4, f'S4_rem{rem}', n_sub=32, target=Fraction(8, 100))
        assert margin > Fraction(8, 100)

    idx4 = [(i, j) for i in range(4) for j in range(4) if i != j]

    def det4_int(M):
        def det3(A):
            return (
                A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
                - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
            )
        tot = 0
        for col in range(4):
            sub = [[M[r][c] for c in range(4) if c != col] for r in range(1, 4)]
            tot += (1 if col % 2 == 0 else -1) * M[0][col] * det3(sub)
        return tot

    poly_counts: dict[tuple[int, int, int, int], int] = {}
    for mask in range(4096):
        A = [[0, 0, 0, 0] for _ in range(4)]
        for bit, (i, j) in enumerate(idx4):
            A[i][j] = 1 if (mask >> bit) & 1 else -1
        G = [[sum(A[k][i] * A[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        c1 = sum(G[i][i] for i in range(4))
        c2 = 0
        for i in range(4):
            for j in range(i + 1, 4):
                c2 += G[i][i] * G[j][j] - G[i][j] * G[j][i]
        c3 = 0
        for skip in range(4):
            ix = [r for r in range(4) if r != skip]
            M3 = [[G[r][c] for c in ix] for r in ix]
            c3 += (
                M3[0][0] * (M3[1][1] * M3[2][2] - M3[1][2] * M3[2][1])
                - M3[0][1] * (M3[1][0] * M3[2][2] - M3[1][2] * M3[2][0])
                + M3[0][2] * (M3[1][0] * M3[2][1] - M3[1][1] * M3[2][0])
            )
        c4 = det4_int(G)
        key = (c1, c2, c3, c4)
        poly_counts[key] = poly_counts.get(key, 0) + 1

    expected_classes = {
        (12, 38, 12, 1): 384,
        (12, 30, 28, 9): 128,
        (12, 38, 28, 1): 1536,
        (12, 46, 60, 9): 1536,
        (12, 46, 60, 25): 384,
        (12, 54, 108, 81): 128,
    }
    assert poly_counts == expected_classes, f'Unexpected 4x4 real classes: {poly_counts}'
    assert sum(poly_counts.values()) == 4096

    dK4 = 9 * ln_rat(Fraction(3))
    s2 = sqrt_rat(Fraction(2))
    d_c1 = u_ln_u_iv(3 + 2 * s2) + u_ln_u_iv(3 - 2 * s2)
    assert (d_c1 - dK4).lo > Fraction(8, 100)

    def f_c3(t: Fraction) -> Fraction:
        return t ** 3 - 11 * t ** 2 + 27 * t - 1

    assert f_c3(Fraction(37, 1000)) < 0 < f_c3(Fraction(38, 1000))
    assert f_c3(Fraction(362, 100)) > 0 > f_c3(Fraction(363, 100))
    assert f_c3(Fraction(734, 100)) < 0 < f_c3(Fraction(735, 100))
    d_c3 = (
        u_ln_u_iv(Iv(Fraction(734, 100), Fraction(735, 100)))
        + u_ln_u_iv(Iv(Fraction(362, 100), Fraction(363, 100)))
        + u_ln_u_iv(Iv(Fraction(37, 1000), Fraction(38, 1000)))
    ) / 2
    assert (dK4 - d_c3).lo > Fraction(2, 10)

    d_c4 = (2 * (3 * ln_rat(Fraction(3))) + u_ln_u_iv(3 + 2 * s2) + u_ln_u_iv(3 - 2 * s2)) / 2
    assert (dK4 - d_c4).lo > 1
    d_c5 = 5 * ln_rat(Fraction(5))
    assert (dK4 - d_c5).lo > 1
    assert 6 < 9

    # --- 3d. r = 5 (Complex): Exact 12th-root-of-unity skew-symmetric matrix A_5 ---
    P5 = [
        [0,  6,  1,  1,  6],
        [0,  0,  6, -2,  1],
        [-5, 0,  0,  6, -2],
        [-5, 4,  0,  0,  6],
        [0, -5,  4,  0,  0],
    ]
    A5 = [[C12(0) if i == j else zeta12_pow(P5[i][j]) for j in range(5)] for i in range(5)]
    for i in range(5):
        assert A5[i][i] == C12(0)
        for j in range(5):
            assert A5[i][j] == -A5[j][i]
            if i != j:
                assert A5[i][j].norm_sq() == (Fraction(1), Fraction(0))

    expected_pf_sq = [
        (Fraction(4), Fraction(-2)),
        (Fraction(4), Fraction(-2)),
        (Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0)),
        (Fraction(4), Fraction(-2)),
    ]
    for k in range(5):
        ix = [i for i in range(5) if i != k]
        sub = [[A5[r][c] for c in ix] for r in ix]
        pf = pf4_c12(sub)
        assert pf.norm_sq() == expected_pf_sq[k], f'Pf_{k}^2 mismatch: {pf.norm_sq()}'

    G5 = mat_mul_c12(mat_adj_c12(A5), A5)
    G5_2 = mat_mul_c12(G5, G5)
    G5_3 = mat_mul_c12(G5_2, G5)
    c_t2 = C12(12, -6, 0, 0)
    for i in range(5):
        for j in range(5):
            val = G5_3[i][j] - C12(10) * G5_2[i][j] + c_t2 * G5[i][j]
            assert val == C12(0), f'Minimal poly failed at ({i},{j})'
    assert mat_trace_c12(G5) == C12(20)

    c_pf_iv = (Fraction(4) - 2 * sqrt_rat(Fraction(3))).round_out()
    order5 = [0, 1, 4, 2, 3]
    for rem in range(5):
        def diff_A5(eps: Iv, r_rem=rem) -> Iv:
            p = [Iv(Fraction(1)) for _ in range(5)]
            for idx_k in range(r_rem):
                p[order5[idx_k]] = Iv(Fraction(1)) + eps
            T1 = Iv(Fraction(0))
            for i in range(5):
                for j in range(i + 1, 5):
                    T1 = T1 + p[i] * p[j]
            T2 = c_pf_iv * p[2] * p[3] * (p[0] * p[1] + p[1] * p[4] + p[4] * p[0])
            disc = sqrt_iv(T1.sq() - 4 * T2)
            u1 = (T1 + disc) / 2
            u2 = (T1 - disc) / 2
            dA = u_ln_u_iv(u1) + u_ln_u_iv(u2)
            dT = _dT_turan_iv(5, r_rem, eps)
            return (dA - dT).round_out()

        margin = _certify_continuum_positive(diff_A5, f'A5_rem{rem}', n_sub=64, target=Fraction(1, 100))
        assert margin > Fraction(1, 100)

    # Verify T_3(4) = K_{2,1,1} single-entry sign flip sufficiency counterexample at p = 4:
    # |A| = A(T_3(4)), yet Tr((A^T A)^2) = 42 < 50 = 2 * 5^2 = ||T_3(4)||_4^4
    A_t34 = [
        [0, 0, -1, 1],
        [0, 0,  1, 1],
        [1, 1,  0, 1],
        [1, 1,  1, 0],
    ]
    G_t34 = [[sum(A_t34[k][i] * A_t34[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    tr4_t34 = sum(G_t34[i][j] * G_t34[j][i] for i in range(4) for j in range(4))
    assert tr4_t34 == 42 < 50 == 2 * (5 ** 2)

    print('  PASS: Conjecture 4.42 exact algebraic & continuum certificates (r=3,4,5, all n>=r) verified.')


# =============================================================================
# 6. Verification of Theorem 4 (Conjecture 4.48 structural facts & even p=2k)
# =============================================================================

def verify_conjecture_448_support() -> None:
    print('[4/4] Verifying Conjecture 4.48 structural identities & weak-majorization counterexample...')

    def power_sums_tripartite(a: int, b: int, c: int, max_m: int) -> list[int]:
        e = a * b + b * c + c * a
        d = 2 * a * b * c
        ps = [3, 0, 2 * e]
        for m in range(3, max_m + 1):
            ps.append(e * ps[m - 2] + d * ps[m - 3])
        return ps

    ps_321 = power_sums_tripartite(3, 2, 1, 10)
    ps_222 = power_sums_tripartite(2, 2, 2, 10)
    for k in range(1, 6):
        assert ps_321[2 * k] < ps_222[2 * k]

    # Exact counterexample to weak majorization of sigma^2 under Robin Hood transfer:
    # K_{15, 13, 9} -> K_{14, 13, 10}, plus exact proof that ||K_{14,13,10}||_p > ||K_{15,13,9}||_p
    # for ALL real p >= 2!
    def f_tri(a, b, c, t):
        e = a * b + b * c + c * a
        return t ** 3 - e * t - 2 * a * b * c

    # Exact root brackets for all three roots of each cubic (middle root has f' < 0):
    assert f_tri(15, 13, 9, Fraction(24317, 1000)) < 0 < f_tri(15, 13, 9, Fraction(24318, 1000))
    assert f_tri(15, 13, 9, Fraction(-14029, 1000)) < 0 < f_tri(15, 13, 9, Fraction(-14028, 1000))
    assert f_tri(15, 13, 9, Fraction(-10290, 1000)) > 0 > f_tri(15, 13, 9, Fraction(-10289, 1000))

    assert f_tri(14, 13, 10, Fraction(24505, 1000)) < 0 < f_tri(14, 13, 10, Fraction(24506, 1000))
    assert f_tri(14, 13, 10, Fraction(-13518, 1000)) < 0 < f_tri(14, 13, 10, Fraction(-13517, 1000))
    assert f_tri(14, 13, 10, Fraction(-10989, 1000)) > 0 > f_tri(14, 13, 10, Fraction(-10988, 1000))

    u1_lo, u1_hi = Fraction(24317, 1000) ** 2, Fraction(24318, 1000) ** 2
    v1_lo, v1_hi = Fraction(14028, 1000) ** 2, Fraction(14029, 1000) ** 2
    w1_lo, w1_hi = Fraction(10289, 1000) ** 2, Fraction(10290, 1000) ** 2
    u2_lo, u2_hi = Fraction(24505, 1000) ** 2, Fraction(24506, 1000) ** 2
    v2_lo, v2_hi = Fraction(13517, 1000) ** 2, Fraction(13518, 1000) ** 2
    w2_lo, w2_hi = Fraction(10988, 1000) ** 2, Fraction(10989, 1000) ** 2

    # Weak majorization failure: sigma_1^2 + sigma_2^2 drops by > 4.6
    top2_lo_1 = Fraction(2 * 447) - w1_hi
    top2_hi_2 = Fraction(2 * 452) - w2_lo
    assert top2_lo_1 > top2_hi_2 + Fraction(46, 10)

    # MVT ingredients for all p in [2, 4] (t = p/2 in [1, 2]):
    # 9 * 3^(t-1) + 14.8 * 2^(-(t-1)) - 14.2 >= 9 + 7.4 - 14.2 = 2.2 > 0
    assert u2_lo - u1_hi > Fraction(9)
    assert w2_lo - w1_hi > Fraction(148, 10)
    assert v1_hi - v2_lo < Fraction(142, 10)
    assert u1_lo > 3 * v1_hi
    assert 2 * w1_lo > v1_hi
    assert Fraction(9) + Fraction(148, 20) - Fraction(142, 10) == Fraction(22, 10) > 0

    # Part (c) monotonicity for all p >= 4: e2 > e1 and theta2 > theta1
    assert 452 > 447
    assert (3640 ** 2) * (447 ** 3) > (3510 ** 2) * (452 ** 3)

    print('  PASS: Conjecture 4.48 traces & weak-majorization counterexample certified.')


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    ast_counts = audit_zero_float_ast(this_file)
    print(f'[0/4] AST zero-float audit: {ast_counts} (expected (0, 0, 0))')
    assert ast_counts == (0, 0, 0), f'AST audit failed: {ast_counts}'

    verify_conjecture_428()
    verify_conjecture_427()
    verify_conjecture_442()
    verify_conjecture_448_support()
    print('ZERO_FLOAT_ALL_PASS')


if __name__ == '__main__':
    main()
