/-
  NikiforovSchatten.lean
  Init-only Lean 4.36.0 formalization of core algebraic, spectral-polynomial,
  cyclotomic-matrix, and combinatorial identities underlying the resolution of
  Nikiforov's Section 4 Schatten p-norm conjectures (LAA 506, 2016, 82 to 138).

  Dependencies: Init only (zero Mathlib, complete kernel proofs,
  axioms subset of {propext, Quot.sound}).
-/

namespace NikiforovSchatten

-- ============================================================================
-- 1. Conjecture 4.28: Weighted AM-GM, Shifted Polynomial, Small N, K_4 - e
-- ============================================================================

/-- Exact integer certificate for the (3/5, 2/5) weighted AM-GM inequality:
    (5/3)^3 * (15/2)^2 = 5^5 / 12 = 3125/12 > 243 = 3^5 (equivalently 5^3 * 15^2 > 3^3 * 2^2 * 3^5),
    so u + 3 > 3 * u^(3/5) for all u > 0. -/
theorem amgm_3_5_certificate : 5 ^ 5 > 12 * 3 ^ 5 ∧ 5 ^ 3 * 15 ^ 2 > 3 ^ 3 * 2 ^ 2 * 3 ^ 5 := by
  decide

/-- Exact integer core of Regime 1 (mbar >= N/2):
    2 * (N*(N+1)/2 - mbar) <= N^2 whenever 2*mbar >= N. -/
theorem conj428_regime1_edge_bound (N mbar : Nat)
    (h1 : N ≤ 2 * mbar) (h2 : 2 * mbar ≤ N * (N + 1)) :
    N * (N + 1) - 2 * mbar ≤ N * N := by
  have hmul : N * (N + 1) = N * N + N := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact identity for n = 3 (P_3 vs K_3): a^2 + 2 - 2*a = (a - 1)^2 + 1 > 0. -/
theorem conj428_n3_P3_strict (a : Int) : a * a + 2 - 2 * a = (a - 1) * (a - 1) + 1 := by
  have h : (a - 1) * (a - 1) = a * a - 2 * a + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  omega

/-- Helper: constructive coefficient merge in Nat without Classical.choice. -/
private theorem nat_m (c d x y : Nat) : (c * x) * (d * y) = (c * d) * (x * y) := by
  calc (c * x) * (d * y) = c * (x * (d * y)) := Nat.mul_assoc _ _ _
    _ = c * (d * (x * y)) := by rw [Nat.mul_left_comm x d y]
    _ = (c * d) * (x * y) := (Nat.mul_assoc _ _ _).symm

/-- Constructive expansion of (4*a^2 + 20*a*b + 26*b^2)^3 in Nat. -/
private theorem nat_quad_cube (a b : Nat) :
    (4 * a ^ 2 + 20 * a * b + 26 * b ^ 2) ^ 3 =
      64 * a ^ 6 + 960 * (a ^ 5 * b) + 6048 * (a ^ 4 * b ^ 2) +
      20480 * (a ^ 3 * b ^ 3) + 39312 * (a ^ 2 * b ^ 4) +
      40560 * (a * b ^ 5) + 17576 * b ^ 6 := by
  let q := 4 * (a * a) + 20 * (a * b) + 26 * (b * b)
  have hq : 4 * a ^ 2 + 20 * a * b + 26 * b ^ 2 = q := by
    simp only [q, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hsq : q * q =
      16 * (a * a * a * a) + 160 * (a * a * a * b) + 608 * (a * a * b * b) +
      1040 * (a * b * b * b) + 676 * (b * b * b * b) := by
    dsimp only [q]
    simp only [Nat.add_mul, Nat.mul_add]
    have t1 : 4 * (a * a) * (4 * (a * a)) = 16 * (a * a * a * a) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    have t2 : 4 * (a * a) * (20 * (a * b)) = 80 * (a * a * a * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    have t3 : 20 * (a * b) * (4 * (a * a)) = 80 * (a * a * a * b) := by
      rw [nat_m]; congr 1; ac_rfl
    have t4 : 4 * (a * a) * (26 * (b * b)) = 104 * (a * a * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    have t5 : 26 * (b * b) * (4 * (a * a)) = 104 * (a * a * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm b a]
    have t6 : 20 * (a * b) * (20 * (a * b)) = 400 * (a * a * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_left_comm, Nat.mul_assoc]
    have t7 : 20 * (a * b) * (26 * (b * b)) = 520 * (a * b * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    have t8 : 26 * (b * b) * (20 * (a * b)) = 520 * (a * b * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_left_comm, Nat.mul_assoc]
    have t9 : 26 * (b * b) * (26 * (b * b)) = 676 * (b * b * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
    omega
  have hcb : (4 * a ^ 2 + 20 * a * b + 26 * b ^ 2) ^ 3 = (q * q) * q := by
    rw [hq]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hcb, hsq]
  dsimp only [q]
  simp only [Nat.add_mul, Nat.mul_add]
  let m6 := a * a * a * a * a * a
  let m5 := a * a * a * a * a * b
  let m4 := a * a * a * a * b * b
  let m3 := a * a * a * b * b * b
  let m2 := a * a * b * b * b * b
  let m1 := a * b * b * b * b * b
  let m0 := b * b * b * b * b * b
  have s1 : 16 * (a * a * a * a) * (4 * (a * a)) = 64 * m6 := by rw [nat_m]; congr 1; simp [m6, Nat.mul_assoc]
  have s2 : 16 * (a * a * a * a) * (20 * (a * b)) = 320 * m5 := by rw [nat_m]; congr 1; simp [m5, Nat.mul_assoc]
  have s3 : 16 * (a * a * a * a) * (26 * (b * b)) = 416 * m4 := by rw [nat_m]; congr 1; simp [m4, Nat.mul_assoc]
  have s4 : 160 * (a * a * a * b) * (4 * (a * a)) = 640 * m5 := by rw [nat_m]; congr 1; dsimp only [m5]; ac_rfl
  have s5 : 160 * (a * a * a * b) * (20 * (a * b)) = 3200 * m4 := by rw [nat_m]; congr 1; dsimp only [m4]; ac_rfl
  have s6 : 160 * (a * a * a * b) * (26 * (b * b)) = 4160 * m3 := by rw [nat_m]; congr 1; dsimp only [m3]; ac_rfl
  have s7 : 608 * (a * a * b * b) * (4 * (a * a)) = 2432 * m4 := by rw [nat_m]; congr 1; dsimp only [m4]; ac_rfl
  have s8 : 608 * (a * a * b * b) * (20 * (a * b)) = 12160 * m3 := by rw [nat_m]; congr 1; dsimp only [m3]; ac_rfl
  have s9 : 608 * (a * a * b * b) * (26 * (b * b)) = 15808 * m2 := by rw [nat_m]; congr 1; dsimp only [m2]; ac_rfl
  have s10 : 1040 * (a * b * b * b) * (4 * (a * a)) = 4160 * m3 := by rw [nat_m]; congr 1; dsimp only [m3]; ac_rfl
  have s11 : 1040 * (a * b * b * b) * (20 * (a * b)) = 20800 * m2 := by rw [nat_m]; congr 1; dsimp only [m2]; ac_rfl
  have s12 : 1040 * (a * b * b * b) * (26 * (b * b)) = 27040 * m1 := by rw [nat_m]; congr 1; dsimp only [m1]; ac_rfl
  have s13 : 676 * (b * b * b * b) * (4 * (a * a)) = 2704 * m2 := by rw [nat_m]; congr 1; dsimp only [m2]; ac_rfl
  have s14 : 676 * (b * b * b * b) * (20 * (a * b)) = 13520 * m1 := by rw [nat_m]; congr 1; dsimp only [m1]; ac_rfl
  have s15 : 676 * (b * b * b * b) * (26 * (b * b)) = 17576 * m0 := by rw [nat_m]; congr 1; dsimp only [m0]; ac_rfl
  have u6 : a ^ 6 = m6 := by simp [m6, Nat.pow_succ, Nat.mul_assoc]
  have u5 : a ^ 5 * b = m5 := by simp [m5, Nat.pow_succ, Nat.mul_assoc]
  have u4 : a ^ 4 * b ^ 2 = m4 := by simp [m4, Nat.pow_succ, Nat.mul_assoc]
  have u3 : a ^ 3 * b ^ 3 = m3 := by simp [m3, Nat.pow_succ, Nat.mul_assoc]
  have u2 : a ^ 2 * b ^ 4 = m2 := by simp [m2, Nat.pow_succ, Nat.mul_assoc]
  have u1 : a * b ^ 5 = m1 := by simp [m1, Nat.pow_succ, Nat.mul_assoc]
  have u0 : b ^ 6 = m0 := by simp [m0, Nat.pow_succ, Nat.mul_assoc]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, u6, u5, u4, u3, u2, u1, u0]
  omega

/-- Constructive expansion of 64 * b * (a + 3*b)^5 in Nat. -/
private theorem nat_lin_pow5 (a b : Nat) :
    64 * b * (a + 3 * b) ^ 5 =
      64 * (a ^ 5 * b) + 960 * (a ^ 4 * b ^ 2) + 5760 * (a ^ 3 * b ^ 3) +
      17280 * (a ^ 2 * b ^ 4) + 25920 * (a * b ^ 5) + 15552 * b ^ 6 := by
  have h2 : (a + 3 * b) * (a + 3 * b) = a * a + 6 * (a * b) + 9 * (b * b) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : a * (3 * b) = 3 * (a * b) := by simp [Nat.mul_left_comm]
    have c2 : 3 * b * a = 3 * (a * b) := by simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm b a]
    have c3 : 3 * b * (3 * b) = 9 * (b * b) := by rw [nat_m]
    rw [c1, c2, c3]
    omega
  let r2 := a * a + 6 * (a * b) + 9 * (b * b)
  have h4 : r2 * r2 =
      a * a * a * a + 12 * (a * a * a * b) + 54 * (a * a * b * b) +
      108 * (a * b * b * b) + 81 * (b * b * b * b) := by
    dsimp only [r2]
    simp only [Nat.add_mul, Nat.mul_add]
    have p1 : (a * a) * (a * a) = a * a * a * a := by simp [Nat.mul_assoc]
    have p2 : (a * a) * (6 * (a * b)) = 6 * (a * a * a * b) := by simp [Nat.mul_left_comm, Nat.mul_assoc]
    have p3 : 6 * (a * b) * (a * a) = 6 * (a * a * a * b) := by ac_rfl
    have p4 : (a * a) * (9 * (b * b)) = 9 * (a * a * b * b) := by simp [Nat.mul_left_comm, Nat.mul_assoc]
    have p5 : 9 * (b * b) * (a * a) = 9 * (a * a * b * b) := by simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm b a]
    have p6 : 6 * (a * b) * (6 * (a * b)) = 36 * (a * a * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_left_comm, Nat.mul_assoc]
    have p7 : 6 * (a * b) * (9 * (b * b)) = 54 * (a * b * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    have p8 : 9 * (b * b) * (6 * (a * b)) = 54 * (a * b * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_left_comm, Nat.mul_assoc]
    have p9 : 9 * (b * b) * (9 * (b * b)) = 81 * (b * b * b * b) := by
      rw [nat_m]; congr 1; simp [Nat.mul_assoc]
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9]
    omega
  have h5 : (a + 3 * b) ^ 5 = (r2 * r2) * (a + 3 * b) := by
    have hp5 : (a + 3 * b) ^ 5 = ((a + 3 * b) * (a + 3 * b)) * ((a + 3 * b) * (a + 3 * b)) * (a + 3 * b) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hp5, h2]
  rw [h5, h4]
  simp only [Nat.add_mul, Nat.mul_add]
  let m5 := a * a * a * a * a * b
  let m4 := a * a * a * a * b * b
  let m3 := a * a * a * b * b * b
  let m2 := a * a * b * b * b * b
  let m1 := a * b * b * b * b * b
  let m0 := b * b * b * b * b * b
  have s1 : 64 * b * (a * a * a * a * a) = 64 * m5 := by dsimp only [m5]; ac_rfl
  have s2 : 64 * b * (a * a * a * a * (3 * b)) = 192 * m4 := by
    have h : a * a * a * a * (3 * b) = 3 * (a * a * a * a * b) := by ac_rfl
    rw [h, nat_m]; congr 1; dsimp only [m4]; ac_rfl
  have s3 : 64 * b * (12 * (a * a * a * b) * a) = 768 * m4 := by
    have h : 12 * (a * a * a * b) * a = 12 * (a * a * a * b * a) := Nat.mul_assoc _ _ _
    rw [h, nat_m]; congr 1; dsimp only [m4]; ac_rfl
  have s4 : 64 * b * (12 * (a * a * a * b) * (3 * b)) = 2304 * m3 := by
    have h : 12 * (a * a * a * b) * (3 * b) = 36 * (a * a * a * b * b) := by rw [nat_m]
    rw [h, nat_m]; congr 1; dsimp only [m3]; ac_rfl
  have s5 : 64 * b * (54 * (a * a * b * b) * a) = 3456 * m3 := by
    have h : 54 * (a * a * b * b) * a = 54 * (a * a * b * b * a) := Nat.mul_assoc _ _ _
    rw [h, nat_m]; congr 1; dsimp only [m3]; ac_rfl
  have s6 : 64 * b * (54 * (a * a * b * b) * (3 * b)) = 10368 * m2 := by
    have h : 54 * (a * a * b * b) * (3 * b) = 162 * (a * a * b * b * b) := by rw [nat_m]
    rw [h, nat_m]; congr 1; dsimp only [m2]; ac_rfl
  have s7 : 64 * b * (108 * (a * b * b * b) * a) = 6912 * m2 := by
    have h : 108 * (a * b * b * b) * a = 108 * (a * b * b * b * a) := Nat.mul_assoc _ _ _
    rw [h, nat_m]; congr 1; dsimp only [m2]; ac_rfl
  have s8 : 64 * b * (108 * (a * b * b * b) * (3 * b)) = 20736 * m1 := by
    have h : 108 * (a * b * b * b) * (3 * b) = 324 * (a * b * b * b * b) := by rw [nat_m]
    rw [h, nat_m]; congr 1; dsimp only [m1]; ac_rfl
  have s9 : 64 * b * (81 * (b * b * b * b) * a) = 5184 * m1 := by
    have h : 81 * (b * b * b * b) * a = 81 * (b * b * b * b * a) := Nat.mul_assoc _ _ _
    rw [h, nat_m]; congr 1; dsimp only [m1]; ac_rfl
  have s10 : 64 * b * (81 * (b * b * b * b) * (3 * b)) = 15552 * m0 := by
    have h : 81 * (b * b * b * b) * (3 * b) = 243 * (b * b * b * b * b) := by rw [nat_m]
    rw [h, nat_m]; congr 1; dsimp only [m0]; ac_rfl
  have u5 : a ^ 5 * b = m5 := by simp [m5, Nat.pow_succ, Nat.mul_assoc]
  have u4 : a ^ 4 * b ^ 2 = m4 := by simp [m4, Nat.pow_succ, Nat.mul_assoc]
  have u3 : a ^ 3 * b ^ 3 = m3 := by simp [m3, Nat.pow_succ, Nat.mul_assoc]
  have u2 : a ^ 2 * b ^ 4 = m2 := by simp [m2, Nat.pow_succ, Nat.mul_assoc]
  have u1 : a * b ^ 5 = m1 := by simp [m1, Nat.pow_succ, Nat.mul_assoc]
  have u0 : b ^ 6 = m0 := by simp [m0, Nat.pow_succ, Nat.mul_assoc]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, u5, u4, u3, u2, u1, u0]
  omega

/-- Exact homogeneous polynomial identity powering Regime 2 for ALL N >= 7.
    For x = y + 5/2 with y = a/b >= 0 (a, b : Nat, b > 0), clearing 2^6 = 64 gives
    ((2*a + 5*b)^2 + b^2)^3 - 64*b*(a + 3*b)^5, which expands with strictly
    positive integer coefficients in a and b. -/
theorem conj428_shifted_poly_identity (a b : Nat) :
    ((2 * a + 5 * b) ^ 2 + b ^ 2) ^ 3 =
      64 * b * (a + 3 * b) ^ 5 +
      (64 * a ^ 6 + 896 * (a ^ 5 * b) + 5088 * (a ^ 4 * b ^ 2) +
       14720 * (a ^ 3 * b ^ 3) + 22032 * (a ^ 2 * b ^ 4) +
       14640 * (a * b ^ 5) + 2024 * b ^ 6) := by
  have h1 : (2 * a + 5 * b) ^ 2 + b ^ 2 = 4 * a ^ 2 + 20 * a * b + 26 * b ^ 2 := by
    have hs : (2 * a + 5 * b) ^ 2 = (2 * a + 5 * b) * (2 * a + 5 * b) := by simp [Nat.pow_succ]
    rw [hs]
    simp only [Nat.add_mul, Nat.mul_add]
    have ha : 2 * a * (2 * a) = 4 * a ^ 2 := by rw [nat_m]; congr 1; simp [Nat.pow_succ]
    have hb : 5 * b * (5 * b) = 25 * b ^ 2 := by rw [nat_m]; congr 1; simp [Nat.pow_succ]
    have hc1 : 2 * a * (5 * b) = 10 * (a * b) := by rw [nat_m]
    have hc2 : 5 * b * (2 * a) = 10 * (a * b) := by rw [nat_m]; congr 1; exact Nat.mul_comm b a
    have h20 : 20 * a * b = 20 * (a * b) := Nat.mul_assoc 20 a b
    rw [ha, hb, hc1, hc2, h20]
    omega
  rw [h1, nat_quad_cube, nat_lin_pow5]
  omega

theorem conj428_shifted_poly_strict_pos (a b : Nat) (hb : b > 0) :
    ((2 * a + 5 * b) ^ 2 + b ^ 2) ^ 3 > 64 * b * (a + 3 * b) ^ 5 := by
  rw [conj428_shifted_poly_identity]
  have hb6 : b ^ 6 > 0 := Nat.pow_pos hb
  omega

/-- Small-N Regime 2 bound for mbar = 1 (N >= 4): 2^10 < 14^3. -/
theorem conj428_small_N_mbar1 : 2 ^ 10 < 14 ^ 3 := by
  decide

/-- Quadratic integer ring Z[sqrt(d)] represented by pairs (u, v) = u + v*sqrt(d). -/
structure ZSqrt (d : Int) where
  u : Int
  v : Int
  deriving DecidableEq, Repr

def ZSqrt.add {d : Int} (x y : ZSqrt d) : ZSqrt d := ⟨x.u + y.u, x.v + y.v⟩
def ZSqrt.mul {d : Int} (x y : ZSqrt d) : ZSqrt d :=
  ⟨x.u * y.u + d * x.v * y.v, x.u * y.v + x.v * y.u⟩

def ZSqrt.pow {d : Int} (x : ZSqrt d) : Nat → ZSqrt d
  | 0 => ⟨1, 0⟩
  | n + 1 => ZSqrt.mul x (ZSqrt.pow x n)

/-- Exact identity in Z[sqrt(2)]: (1 + sqrt(2))^10 = 3363 + 2378*sqrt(2). -/
theorem conj428_one_plus_sqrt2_pow10 :
    ZSqrt.pow (⟨1, 1⟩ : ZSqrt 2) 10 = ⟨3363, 2378⟩ := by
  rfl

/-- Small-N Regime 2 bound for mbar = 2 (N = 5, 6):
    since sqrt(2) < 3/2, (1 + sqrt(2))^10 < 3363 + 2378*(3/2) = 6930 < 9261 = 21^3. -/
theorem conj428_small_N_mbar2_bound :
    2 * 3363 + 3 * 2378 < 2 * 21 ^ 3 ∧ (2 : Int) * 2 ^ 2 < 3 ^ 2 := by
  decide

/-- Exact K_4 - e identity in Z[sqrt(17)]:
    (1 + sqrt(17))^2 + (sqrt(17) - 1)^2 = 36 = 4 * 3^2, i.e., a^2 + b^2 = 3^2. -/
theorem conj428_K4_minus_e_sum_sq :
    ZSqrt.add (ZSqrt.pow (⟨1, 1⟩ : ZSqrt 17) 2) (ZSqrt.pow (⟨-1, 1⟩ : ZSqrt 17) 2) = ⟨36, 0⟩ := by
  rfl

-- ============================================================================
-- 2. Conjecture 4.27: Exact Refutations at m = 2, 3, 4
-- ============================================================================

/-- m = 2, p = 4 refutation (P_3): in Z[sqrt(17)], with 2*L(2) = -1 + sqrt(17),
    (2*L(2))^4 + 8*(2*L(2)) = 16*(24 - 4*sqrt(17)), and 8 > 24 - 4*sqrt(17)
    is equivalent to 4*sqrt(17) > 16, i.e., 16*17 > 16^2. -/
theorem conj427_m2_p4_refutation :
    ZSqrt.add (ZSqrt.pow (⟨-1, 1⟩ : ZSqrt 17) 4) ⟨-8, 8⟩ = ⟨384, -64⟩ ∧
    16 * 17 > 16 ^ 2 := by
  decide

/-- m = 2, p = 5 refutation (P_3): in Z[sqrt(17)], with 2*L(2) = -1 + sqrt(17),
    (2*L(2))^5 + 16*(2*L(2)) = 32*(15*sqrt(17) - 51), and 8*sqrt(2) > 15*sqrt(17) - 51
    reduces to 2 * 102^2 = 20808 > 18769 = 137^2. -/
theorem conj427_m2_p5_refutation :
    ZSqrt.add (ZSqrt.pow (⟨-1, 1⟩ : ZSqrt 17) 5) ⟨-16, 16⟩ = ⟨-1632, 480⟩ ∧
    2 * 102 ^ 2 > 137 ^ 2 := by
  decide

/-- m = 3, p = 4 equality counterexample (K_{1,3} vs K_3):
    ||K_{1,3}||_4^4 = 2 * 3^2 = 18 = 2^4 + 2 = ||K_3||_4^4. -/
theorem conj427_m3_p4_equality : 2 * 3 ^ 2 = 2 ^ 4 + 2 := by
  decide

/-- m = 4, p = 3 refutation (C_4 and K_{1,4}): in Z[sqrt(33)], with 2*L(4) = -1 + sqrt(33),
    (2*L(4))^3 + 4*(2*L(4)) = 8*(5*sqrt(33) - 13), and 16 > 5*sqrt(33) - 13
    is equivalent to 29 > 5*sqrt(33), i.e., 29^2 > 25*33. -/
theorem conj427_m4_p3_refutation :
    ZSqrt.add (ZSqrt.pow (⟨-1, 1⟩ : ZSqrt 33) 3) ⟨-4, 4⟩ = ⟨-104, 40⟩ ∧
    29 ^ 2 > 25 * 33 := by
  decide

-- ============================================================================
-- 3. Conjecture 4.42: Universal r = 3 Identity & Exact Z[zeta_12] Witnesses
-- ============================================================================

/-- Universal tripartite p = 4 identity for ALL x, y : Int:
    (x + y)^4 + x^4 + y^4 = 2 * (x^2 + x*y + y^2)^2.
    Implies ||T_3(n)||_4^4 = 2 * e(T_3(n))^2 = ||S_3(T_3(n))||_4^4 for EVERY n >= 3. -/
theorem conj442_r3_tripartite_p4_identity (x y : Int) :
    (x + y) ^ 4 + x ^ 4 + y ^ 4 = 2 * (x ^ 2 + x * y + y ^ 2) ^ 2 := by
  let t4 := x * x * x * x
  let t3 := x * x * x * y
  let t2 := x * x * y * y
  let t1 := x * y * y * y
  let t0 := y * y * y * y
  have h2 : (x + y) ^ 2 = x * x + 2 * (x * y) + y * y := by
    have hs : (x + y) ^ 2 = (x + y) * (x + y) := by simp [Int.pow_succ]
    rw [hs, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    omega
  have h4 : (x + y) ^ 4 = t4 + 4 * t3 + 6 * t2 + 4 * t1 + t0 := by
    have h4eq : (x + y) ^ 4 = ((x + y) ^ 2) * ((x + y) ^ 2) := by
      simp [Int.pow_succ, Int.mul_assoc]
    rw [h4eq, h2]
    simp only [Int.add_mul, Int.mul_add]
    have a1 : (x * x) * (x * x) = t4 := by simp [t4, Int.mul_assoc]
    have a2 : (x * x) * (2 * (x * y)) = 2 * t3 := by simp [t3, Int.mul_left_comm, Int.mul_assoc]
    have a3 : (2 * (x * y)) * (x * x) = 2 * t3 := by dsimp only [t3]; ac_rfl
    have a4 : (x * x) * (y * y) = t2 := by simp [t2, Int.mul_assoc]
    have a5 : (y * y) * (x * x) = t2 := by simp [t2, Int.mul_left_comm, Int.mul_assoc, Int.mul_comm y x]
    have a6 : (2 * (x * y)) * (2 * (x * y)) = 4 * t2 := by
      have c22 : (2 : Int) * (2 * t2) = 4 * t2 := by omega
      have csh : (2 * (x * y)) * (2 * (x * y)) = 2 * (2 * t2) := by
        simp [t2, Int.mul_left_comm, Int.mul_assoc]
      rw [csh, c22]
    have a7 : (2 * (x * y)) * (y * y) = 2 * t1 := by simp [t1, Int.mul_left_comm, Int.mul_assoc]
    have a8 : (y * y) * (2 * (x * y)) = 2 * t1 := by simp [t1, Int.mul_left_comm, Int.mul_assoc]
    have a9 : (y * y) * (y * y) = t0 := by simp [t0, Int.mul_assoc]
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9]
    omega
  have hR : (x ^ 2 + x * y + y ^ 2) ^ 2 = t4 + 2 * t3 + 3 * t2 + 2 * t1 + t0 := by
    have hx2 : x ^ 2 = x * x := by simp [Int.pow_succ]
    have hy2 : y ^ 2 = y * y := by simp [Int.pow_succ]
    have hs : ∀ u : Int, u ^ 2 = u * u := fun u => by simp [Int.pow_succ]
    rw [hs, hx2, hy2]
    simp only [Int.add_mul, Int.mul_add]
    have b1 : (x * x) * (x * x) = t4 := by simp [t4, Int.mul_assoc]
    have b2 : (x * x) * (x * y) = t3 := by simp [t3, Int.mul_assoc]
    have b3 : (x * y) * (x * x) = t3 := by dsimp only [t3]; ac_rfl
    have b4 : (x * x) * (y * y) = t2 := by simp [t2, Int.mul_assoc]
    have b5 : (y * y) * (x * x) = t2 := by simp [t2, Int.mul_left_comm, Int.mul_assoc, Int.mul_comm y x]
    have b6 : (x * y) * (x * y) = t2 := by simp [t2, Int.mul_left_comm, Int.mul_assoc]
    have b7 : (x * y) * (y * y) = t1 := by simp [t1, Int.mul_assoc]
    have b8 : (y * y) * (x * y) = t1 := by simp [t1, Int.mul_left_comm, Int.mul_assoc]
    have b9 : (y * y) * (y * y) = t0 := by simp [t0, Int.mul_assoc]
    rw [b1, b2, b3, b4, b5, b6, b7, b8, b9]
    omega
  have hx4 : x ^ 4 = t4 := by simp [t4, Int.pow_succ, Int.mul_assoc]
  have hy4 : y ^ 4 = t0 := by simp [t0, Int.pow_succ, Int.mul_assoc]
  rw [h4, hx4, hy4, hR]
  omega

/-- Exact cyclotomic integer ring Z[sqrt(3), i]:
    element (a, b, c, d) represents a + b*sqrt(3) + c*i + d*sqrt(3)*i.
    We represent matrices scaled by 2 (so 2*zeta_12 = sqrt(3) + i has pure integer coords). -/
structure Z12 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Z12.zero : Z12 := ⟨0, 0, 0, 0⟩
def Z12.ofInt (n : Int) : Z12 := ⟨n, 0, 0, 0⟩
def Z12.add (x y : Z12) : Z12 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def Z12.sub (x y : Z12) : Z12 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def Z12.neg (x : Z12) : Z12 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def Z12.conj (x : Z12) : Z12 := ⟨x.a, x.b, -x.c, -x.d⟩

def Z12.mul (x y : Z12) : Z12 :=
  ⟨x.a * y.a + 3 * x.b * y.b - (x.c * y.c + 3 * x.d * y.d),
   x.a * y.b + x.b * y.a - (x.c * y.d + x.d * y.c),
   x.a * y.c + 3 * x.b * y.d + x.c * y.a + 3 * x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

/-- 2 * e^(i * k * pi / 6) in Z[sqrt(3), i] for k in Z. -/
def twoZeta12 (k : Int) : Z12 :=
  match k % 12 with
  | 0  => ⟨ 2,  0,  0,  0⟩
  | 1  => ⟨ 0,  1,  1,  0⟩
  | 2  => ⟨ 1,  0,  0,  1⟩
  | 3  => ⟨ 0,  0,  2,  0⟩
  | 4  => ⟨-1,  0,  0,  1⟩
  | 5  => ⟨ 0, -1,  1,  0⟩
  | 6  => ⟨-2,  0,  0,  0⟩
  | 7  => ⟨ 0, -1, -1,  0⟩
  | 8  => ⟨-1,  0,  0, -1⟩
  | 9  => ⟨ 0,  0, -2,  0⟩
  | 10 => ⟨ 1,  0,  0, -1⟩
  | _  => ⟨ 0,  1, -1,  0⟩

def Mat (n : Nat) := Fin n → Fin n → Z12

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j =>
    (List.finRange n).foldl (fun acc k => Z12.add acc (Z12.mul (A i k) (B k j))) Z12.zero

def matAdj {n : Nat} (A : Mat n) : Mat n :=
  fun i j => (A j i).conj

def matTrace {n : Nat} (A : Mat n) : Z12 :=
  (List.finRange n).foldl (fun acc i => Z12.add acc (A i i)) Z12.zero

def matEq {n : Nat} (A B : Mat n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => A i j == B i j

def matIsSkew {n : Nat} (A : Mat n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => A i j == (A j i).neg

def pf4 (M : Mat 4) : Z12 :=
  Z12.add
    (Z12.sub (Z12.mul (M 0 1) (M 2 3)) (Z12.mul (M 0 2) (M 1 3)))
    (Z12.mul (M 0 3) (M 1 2))

-- --- 3a. r = 3: S_3 (unscaled integer matrix) ---
def matS3 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Z12.ofInt 1   | 0, 2 => Z12.ofInt (-1)
  | 1, 0 => Z12.ofInt (-1) | 1, 2 => Z12.ofInt 1
  | 2, 0 => Z12.ofInt 1   | 2, 1 => Z12.ofInt (-1)
  | _, _ => Z12.zero

def gramS3 : Mat 3 := matMul (matAdj matS3) matS3

theorem conj442_S3_skew_and_gram :
    matIsSkew matS3 = true ∧
    matTrace gramS3 = Z12.ofInt 6 ∧
    matEq (matMul gramS3 gramS3) (fun i j => Z12.mul (Z12.ofInt 3) (gramS3 i j)) = true := by
  decide

-- --- 3b. r = 4 (Real): S_4 (transitive tournament, unscaled integer matrix) ---
def matS4 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => Z12.ofInt 1
  | 1, 0 | 2, 0 | 3, 0 | 2, 1 | 3, 1 | 3, 2 => Z12.ofInt (-1)
  | _, _ => Z12.zero

def gramS4 : Mat 4 := matMul (matAdj matS4) matS4

def idMat4 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => Z12.ofInt 1
  | _, _ => Z12.zero

theorem conj442_S4_skew_pf_and_gram :
    matIsSkew matS4 = true ∧
    pf4 matS4 = Z12.ofInt 1 ∧
    matEq
      (fun i j =>
        Z12.add
          (Z12.sub (matMul gramS4 gramS4 i j) (Z12.mul (Z12.ofInt 6) (gramS4 i j)))
          (idMat4 i j))
      (fun _ _ => Z12.zero) = true := by
  decide

-- --- 3c. r = 4 (Complex): 2 * B_4 (cube roots of unity in Z12) ---
def twoB4 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => twoZeta12 0   | 0, 2 => twoZeta12 0   | 0, 3 => twoZeta12 0
  | 1, 0 => twoZeta12 6   | 1, 2 => twoZeta12 8   | 1, 3 => twoZeta12 10
  | 2, 0 => twoZeta12 6   | 2, 1 => twoZeta12 2   | 2, 3 => twoZeta12 0
  | 3, 0 => twoZeta12 6   | 3, 1 => twoZeta12 4   | 3, 2 => twoZeta12 6
  | _, _ => Z12.zero

def gramTwoB4 : Mat 4 := matMul (matAdj twoB4) twoB4

/-- Exact skew-symmetry, Pfaffian = 0, unimodularity (|2*b_ij|^2 = 4), and
    ((2*B_4)^*(2*B_4))^2 = 24 * ((2*B_4)^*(2*B_4)), i.e. (B_4^* B_4)^2 = 6 * (B_4^* B_4). -/
theorem conj442_B4_exact_rank2 :
    matIsSkew twoB4 = true ∧
    pf4 twoB4 = Z12.zero ∧
    matTrace gramTwoB4 = Z12.ofInt 48 ∧
    matEq (matMul gramTwoB4 gramTwoB4)
      (fun i j => Z12.mul (Z12.ofInt 24) (gramTwoB4 i j)) = true := by
  decide

-- --- 3d. r = 5 (Complex): 2 * A_5 (12th roots of unity in Z12) ---
def twoA5 : Mat 5 := fun i j =>
  match i.val, j.val with
  | 0, 1 => twoZeta12 6  | 0, 2 => twoZeta12 1  | 0, 3 => twoZeta12 1  | 0, 4 => twoZeta12 6
  | 1, 0 => twoZeta12 0  | 1, 2 => twoZeta12 6  | 1, 3 => twoZeta12 10 | 1, 4 => twoZeta12 1
  | 2, 0 => twoZeta12 7  | 2, 1 => twoZeta12 0  | 2, 3 => twoZeta12 6  | 2, 4 => twoZeta12 10
  | 3, 0 => twoZeta12 7  | 3, 1 => twoZeta12 4  | 3, 2 => twoZeta12 0  | 3, 4 => twoZeta12 6
  | 4, 0 => twoZeta12 0  | 4, 1 => twoZeta12 7  | 4, 2 => twoZeta12 4  | 4, 3 => twoZeta12 0
  | _, _ => Z12.zero

def skipIdx (skip : Nat) (k : Fin 4) : Fin 5 :=
  match skip, k.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4
  | _, 0 => 0 | _, 1 => 1 | _, 2 => 2 | _, _ => 3

def subMat4 (M : Mat 5) (skip : Nat) : Mat 4 :=
  fun i j => M (skipIdx skip i) (skipIdx skip j)

def gramTwoA5 : Mat 5 := matMul (matAdj twoA5) twoA5
def gramTwoA5_2 : Mat 5 := matMul gramTwoA5 gramTwoA5
def gramTwoA5_3 : Mat 5 := matMul gramTwoA5_2 gramTwoA5

/-- Exact skew-symmetry, exact 5 principal 4x4 Pfaffian squared moduli
    (|Pf_k(2*A_5)|^2 = 64 - 32*sqrt(3) for k in {0,1,4} and 0 for k in {2,3},
     i.e., |Pf_k(A_5)|^2 = 4 - 2*sqrt(3) and 0),
    and exact minimal polynomial H^3 - 40*H^2 + (192 - 96*sqrt(3))*H = 0
    for H = (2*A_5)^*(2*A_5) = 4*(A_5^* A_5). -/
theorem conj442_A5_exact_pfaffians_and_minpoly :
    matIsSkew twoA5 = true ∧
    matTrace gramTwoA5 = Z12.ofInt 80 ∧
    (let p0 := pf4 (subMat4 twoA5 0); Z12.mul p0 p0.conj = ⟨64, -32, 0, 0⟩) ∧
    (let p1 := pf4 (subMat4 twoA5 1); Z12.mul p1 p1.conj = ⟨64, -32, 0, 0⟩) ∧
    pf4 (subMat4 twoA5 2) = Z12.zero ∧
    pf4 (subMat4 twoA5 3) = Z12.zero ∧
    (let p4 := pf4 (subMat4 twoA5 4); Z12.mul p4 p4.conj = ⟨64, -32, 0, 0⟩) ∧
    matEq
      (fun i j =>
        Z12.add
          (Z12.sub (gramTwoA5_3 i j) (Z12.mul (Z12.ofInt 40) (gramTwoA5_2 i j)))
          (Z12.mul ⟨192, -96, 0, 0⟩ (gramTwoA5 i j)))
      (fun _ _ => Z12.zero) = true := by
  decide

-- ============================================================================
-- 4. Conjecture 4.48: Combinatorial Robin Hood Block-Weight Monotonicity
-- ============================================================================

/-- Core combinatorial step of even-2k Schur-concavity for complete r-partite graphs:
    under (a, b) -> (a - 1, b + 1) with a >= b + 2, the sum a + b is invariant while
    the product a * b strictly increases. -/
theorem conj448_robin_hood_product_increase (a b : Int) (h : a ≥ b + 2) :
    (a - 1) + (b + 1) = a + b ∧ (a - 1) * (b + 1) > a * b := by
  constructor
  · omega
  · have hmul : (a - 1) * (b + 1) - a * b = a - b - 1 := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      omega
    omega

/-- Exact integer certificate that theta(K_{14,13,10}) > theta(K_{15,13,9}):
    (2*14*13*10)^2 * 447^3 > (2*15*13*9)^2 * 452^3. -/
theorem conj448_K14_13_10_theta_gt :
    3640 ^ 2 * 447 ^ 3 > 3510 ^ 2 * 452 ^ 3 := by
  decide

end NikiforovSchatten
