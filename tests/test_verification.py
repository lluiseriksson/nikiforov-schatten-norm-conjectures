"""
Layer 3: Pytest verification suite with adversarial negative controls.
Run with: pytest -W error -v
"""

import pathlib
import sys
import tempfile
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'verify'))

import verify_zero_float as zf
import hp_check as hp


# ---------------------------------------------------------------------------
# Positive End-to-End Verification Tests
# ---------------------------------------------------------------------------

def test_ast_zero_float_strict():
    counts = zf.audit_zero_float_ast(ROOT / 'verify' / 'verify_zero_float.py')
    assert counts == (0, 0, 0)


def test_zero_float_all_theorems():
    zf.verify_conjecture_428()
    zf.verify_conjecture_427()
    zf.verify_conjecture_442()
    zf.verify_conjecture_448_support()


def test_hp_55_digits_all_theorems():
    hp.verify_hp_conjecture_428()
    hp.verify_hp_conjecture_427()
    hp.verify_hp_conjecture_442()
    hp.verify_hp_conjecture_448()


# ---------------------------------------------------------------------------
# Adversarial Negative Controls (Must Reject Invalid Inputs / Claims)
# ---------------------------------------------------------------------------

def test_negative_ast_catches_float_literal_call_and_import():
    with tempfile.TemporaryDirectory() as tmp:
        p1 = pathlib.Path(tmp) / 'bad_lit.py'
        p1.write_text('x = 1.5\n', encoding='utf-8')
        assert zf.audit_zero_float_ast(p1) == (1, 0, 0)

        p2 = pathlib.Path(tmp) / 'bad_call.py'
        p2.write_text('x = float(3)\n', encoding='utf-8')
        assert zf.audit_zero_float_ast(p2) == (0, 1, 0)

        p3 = pathlib.Path(tmp) / 'bad_imp.py'
        p3.write_text('from math import sqrt\n', encoding='utf-8')
        assert zf.audit_zero_float_ast(p3) == (0, 0, 1)


def test_negative_interval_domain_guards():
    with pytest.raises(AssertionError):
        zf.Iv(Fraction(2), Fraction(1))
    with pytest.raises(AssertionError):
        zf.sqrt_rat(Fraction(-1, 4))
    with pytest.raises(AssertionError):
        zf.ln_rat(Fraction(0))
    with pytest.raises(AssertionError):
        zf.ln_rat(Fraction(-3))
    with pytest.raises(AssertionError):
        _ = zf.Iv(Fraction(1)) / zf.Iv(Fraction(-1), Fraction(1))


def test_negative_conj427_m18_must_not_violate():
    # Adversarially claim m = 18 violates Conjecture 4.27 near p = 2+; must fail!
    L18 = (zf.sqrt_rat(Fraction(8 * 18 + 1)) - 1) / 2
    diff = 18 * zf.ln_rat(Fraction(18)) - zf.x2_ln_x_iv(L18)
    assert diff.hi < 0  # Strictly negative: m=18 obeys the conjecture!


def test_negative_conj427_m17_must_not_obey():
    # Adversarially claim m = 17 obeys Conjecture 4.27 near p = 2+; must fail!
    L17 = (zf.sqrt_rat(Fraction(8 * 17 + 1)) - 1) / 2
    diff = zf.x2_ln_x_iv(L17) - 17 * zf.ln_rat(Fraction(17))
    assert diff.hi < 0  # Strictly negative: m=17 violates the conjecture!


def test_negative_continuum_certifier_rejects_bad_function():
    # Adversarially pass a function that dips negative at eps = 1/2
    def bad_fn(eps: zf.Iv) -> zf.Iv:
        return (eps - Fraction(1, 2)).sq() - Fraction(1, 100)

    with pytest.raises(AssertionError):
        zf._certify_continuum_positive(bad_fn, 'bad_test', n_sub=8)


def test_negative_wrong_A5_part_order_rejected_at_rem4():
    # Ordering [2, 3, 0, 1, 4] puts larger parts on orthogonal poles {2,3}, which FAILS at rem=2!
    c_pf_iv = (Fraction(4) - 2 * zf.sqrt_rat(Fraction(3))).round_out()
    bad_order = [2, 3, 0, 1, 4]

    def bad_diff_A5(eps: zf.Iv) -> zf.Iv:
        p = [zf.Iv(Fraction(1)) for _ in range(5)]
        for idx_k in range(2):  # rem = 2
            p[bad_order[idx_k]] = zf.Iv(Fraction(1)) + eps
        T1 = zf.Iv(Fraction(0))
        for i in range(5):
            for j in range(i + 1, 5):
                T1 = T1 + p[i] * p[j]
        T2 = c_pf_iv * p[2] * p[3] * (p[0] * p[1] + p[1] * p[4] + p[4] * p[0])
        disc = zf.sqrt_iv(T1.sq() - 4 * T2)
        u1 = (T1 + disc) / 2
        u2 = (T1 - disc) / 2
        dA = zf.u_ln_u_iv(u1) + zf.u_ln_u_iv(u2)
        dT = zf._dT_turan_iv(5, 2, eps)
        return (dA - dT).round_out()

    with pytest.raises(AssertionError):
        zf._certify_continuum_positive(bad_diff_A5, 'bad_A5_order', n_sub=16)


def test_negative_B4_corrupted_entry_breaks_pfaffian():
    # Flip sign of B4[1][3] from -w to +w: Pfaffian must become nonzero!
    w = zf.zeta12_pow(4)
    w2 = zf.zeta12_pow(8)
    B4_bad = [
        [zf.C12(0), zf.C12(1), zf.C12(1), zf.C12(1)],
        [zf.C12(-1), zf.C12(0), w2, w],  # corrupted sign!
        [zf.C12(-1), -w2, zf.C12(0), zf.C12(1)],
        [zf.C12(-1), -w, zf.C12(-1), zf.C12(0)],
    ]
    assert zf.pf4_c12(B4_bad) != zf.C12(0)
