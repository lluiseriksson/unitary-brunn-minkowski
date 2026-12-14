/-
  UnitaryBM.lean
  Constructive Init-only Lean 4.36.0 formalization of the exact algebraic,
  spectral, and threshold theorems in:
    "Asymptotic Sectional Reduction, Universal Complex Refutations,
     and Spectral Thresholds for Unitary Brunn-Minkowski Inequalities"
  Author: Lluis Eriksson
  Axiom budget: strictly subset of {propext, Quot.sound} (zero Classical.choice).
-/

namespace UnitaryBM

/-- Helper: elementary constructive square nonnegativity on Int. -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x :=
  if h : 0 ≤ x then Int.mul_nonneg h h
  else Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Helper: move a factor past a product to normalize monomials cleanly. -/
private theorem mul_comm_3 (a b c : Int) : a * (b * c) = b * (a * c) :=
  Int.mul_left_comm a b c

/-! ### Theorem 1: H_{1,1} Ball-Perturbation Barrier -/

/-- Numerator of the U(n) Weingarten H_{1,1} second variation at the unit ball B,
    where twoTheta = 2 * Theta(E) <= k for every real k-plane E in C^n. -/
def ballNumerator (n k twoTheta : Int) : Int :=
  2 * n * twoTheta - k * (k - 1) * (n + 1)

/-- Theorem 1(a): For EVERY n >= 2, EVERY k >= 3, and EVERY admissible
    twoTheta <= k, the H_{1,1} ball-perturbation numerator is strictly negative. -/
theorem thm1_ball_blindness_k_ge_3 (n k twoTheta : Int)
    (hn : 2 ≤ n) (hk : 3 ≤ k) (hth : twoTheta ≤ k) :
    ballNumerator n k twoTheta < 0 := by
  unfold ballNumerator
  have h1 : 2 * n * twoTheta ≤ 2 * n * k :=
    Int.mul_le_mul_of_nonneg_left hth (by omega)
  have hstep1 : 2 * k ≤ k * (k - 1) := by
    have heq : k * (k - 1) - 2 * k = k * (k - 3) := by
      rw [Int.mul_sub, Int.mul_sub]
      have : k * 3 = 3 * k := Int.mul_comm k 3
      omega
    have hnn : 0 ≤ k * (k - 3) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hstep2 : 2 * n * k ≤ k * (k - 1) * n := by
    have : 2 * n * k = (2 * k) * n := by rw [Int.mul_right_comm]
    rw [this]
    exact Int.mul_le_mul_of_nonneg_right hstep1 (by omega)
  have hstep3 : 0 < k * (k - 1) := Int.mul_pos (by omega) (by omega)
  have hstep4 : k * (k - 1) * (n + 1) = k * (k - 1) * n + k * (k - 1) := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-- Theorem 1(b): At k = 2, the H_{1,1} ball-perturbation threshold recovers
    cos^2(theta) = (n + 1) / (2n) identically. -/
theorem thm1_deg2_exact_threshold (n tn td : Int) :
    (4 * n * tn > 2 * (n + 1) * td) ↔ (2 * n * tn > (n + 1) * td) := by
  have h1 : 4 * n * tn = 2 * (2 * n * tn) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    have : (2 : Int) * 2 = 4 := rfl
    rw [this]
  have h2 : 2 * (n + 1) * td = 2 * ((n + 1) * td) := Int.mul_assoc 2 (n + 1) td
  rw [h1, h2]
  constructor <;> intro h <;> omega

/-! ### Theorem 2: Exact Degree-2 Spherical-Harmonic Eigenvalues & Spectral Window -/

/-- Exact eigenvalue lambda_{p,q} of omega_{2d-2} D_nu on H_{p,q}(S^{2d-1})
    for nu = c0 * mu_{2,0}^{(d)} + c1 * mu_{2,1}^{(d)}. -/
def eigD (d p q c0 c1 : Int) : Int :=
  ((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (1 - (p - q) * (p - q)) +
  (2 * c0 - c1) * (2 * (d - 1) * (1 - p - q) - 4 * p * q)

/-- Exact linearity of eigD in the valuation coefficients (c0, c1). -/
theorem eigD_linear (d p q a b c0 c1 c0' c1' : Int) :
    eigD d p q (a * c0 + b * c0') (a * c1 + b * c1') =
      a * eigD d p q c0 c1 + b * eigD d p q c0' c1' := by
  unfold eigD
  have h1 : (2 * d - 1) * (a * c1 + b * c1') - 2 * (d - 1) * (a * c0 + b * c0') =
            a * ((2 * d - 1) * c1 - 2 * (d - 1) * c0) +
            b * ((2 * d - 1) * c1' - 2 * (d - 1) * c0') := by
    have e1 : (2 * d - 1) * (a * c1 + b * c1') = a * ((2 * d - 1) * c1) + b * ((2 * d - 1) * c1') := by
      rw [Int.mul_add, Int.mul_left_comm (2 * d - 1) a c1, Int.mul_left_comm (2 * d - 1) b c1']
    have e2 : 2 * (d - 1) * (a * c0 + b * c0') = a * (2 * (d - 1) * c0) + b * (2 * (d - 1) * c0') := by
      rw [Int.mul_add, Int.mul_left_comm (2 * (d - 1)) a c0, Int.mul_left_comm (2 * (d - 1)) b c0']
    rw [e1, e2]
    have e3 : a * ((2 * d - 1) * c1 - 2 * (d - 1) * c0) =
              a * ((2 * d - 1) * c1) - a * (2 * (d - 1) * c0) := Int.mul_sub _ _ _
    have e4 : b * ((2 * d - 1) * c1' - 2 * (d - 1) * c0') =
              b * ((2 * d - 1) * c1') - b * (2 * (d - 1) * c0') := Int.mul_sub _ _ _
    rw [e3, e4]
    omega
  have h2 : 2 * (a * c0 + b * c0') - (a * c1 + b * c1') =
            a * (2 * c0 - c1) + b * (2 * c0' - c1') := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub,
        Int.mul_left_comm 2 a c0, Int.mul_left_comm 2 b c0']
    omega
  rw [h1, h2]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

/-- Helper: A + B * (2*(d-1)) = 2*(d-1)*c0 + c1. -/
private theorem coeff_H00_id (d c0 c1 : Int) :
    ((2 * d - 1) * c1 - 2 * (d - 1) * c0) + (2 * c0 - c1) * (2 * (d - 1)) =
      2 * (d - 1) * c0 + c1 := by
  have h1 : (2 * c0 - c1) * (2 * (d - 1)) = 4 * (d * c0) - 4 * c0 - 2 * (d * c1) + 2 * c1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_assoc]
    have e1 : c0 * (2 * d) = 2 * (d * c0) := by rw [Int.mul_left_comm, Int.mul_comm c0 d]
    have e2 : c0 * 2 = 2 * c0 := Int.mul_comm c0 2
    have e3 : c1 * (2 * d) = 2 * (d * c1) := by rw [Int.mul_left_comm, Int.mul_comm c1 d]
    have e4 : c1 * 2 = 2 * c1 := Int.mul_comm c1 2
    rw [e1, e2, e3, e4]; omega
  have h2 : (2 * d - 1) * c1 - 2 * (d - 1) * c0 = 2 * (d * c1) - c1 - 2 * (d * c0) + 2 * c0 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
    omega
  have h3 : 2 * (d - 1) * c0 + c1 = 2 * (d * c0) - 2 * c0 + c1 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
  rw [h1, h2, h3]; omega

/-- Theorem 2(a): Positive eigenvalue on constants H_{0,0}. -/
theorem thm2_eig_H00_pos (d c0 c1 : Int) (hd : 2 ≤ d) (hc0 : 0 < c0) (hc1 : 0 ≤ c1) :
    eigD d 0 0 c0 c1 = 2 * (d - 1) * c0 + c1 ∧ 0 < eigD d 0 0 c0 c1 := by
  have heq : eigD d 0 0 c0 c1 = 2 * (d - 1) * c0 + c1 := by
    unfold eigD
    have h0 : (1 - (0 - 0) * (0 - 0) : Int) = 1 := rfl
    have h0' : (2 * (d - 1) * (1 - 0 - 0) - 4 * 0 * 0 : Int) = 2 * (d - 1) := by omega
    rw [h0, h0', Int.mul_one]
    exact coeff_H00_id d c0 c1
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < (d - 1) * c0 := Int.mul_pos (by omega) hc0
  have h2 : 2 * (d - 1) * c0 = 2 * ((d - 1) * c0) := Int.mul_assoc 2 (d - 1) c0
  rw [h2]; omega

/-- Theorem 2(b): Exact translation kernel on H_{1,0} and H_{0,1}. -/
theorem thm2_eig_translation_zero (d c0 c1 : Int) :
    eigD d 1 0 c0 c1 = 0 ∧ eigD d 0 1 c0 c1 = 0 := by
  constructor <;> unfold eigD <;> simp

/-- Theorem 2(c): Exact eigenvalue on H_{1,1} giving the sharp upper threshold. -/
theorem thm2_eig_H11_exact (d c0 c1 : Int) :
    eigD d 1 1 c0 c1 = (4 * d + 1) * c1 - 2 * (3 * d + 1) * c0 := by
  unfold eigD
  have h1 : (1 - (1 - 1) * (1 - 1) : Int) = 1 := rfl
  have h2 : (2 * (d - 1) * (1 - 1 - 1) - 4 * 1 * 1 : Int) = -(2 * d + 2) := by omega
  rw [h1, h2, Int.mul_one]
  simp only [Int.mul_neg, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
             Int.one_mul, Int.mul_one, Int.mul_assoc]
  have e1 : c0 * (2 * d) = 2 * (d * c0) := by rw [Int.mul_left_comm, Int.mul_comm c0 d]
  have e2 : c0 * 2 = 2 * c0 := Int.mul_comm c0 2
  have e3 : c1 * (2 * d) = 2 * (d * c1) := by rw [Int.mul_left_comm, Int.mul_comm c1 d]
  have e4 : c1 * 2 = 2 * c1 := Int.mul_comm c1 2
  rw [e1, e2, e3, e4]; omega

/-- Theorem 2(d): Exact factorization of the H_{m,0} eigenvalue. -/
theorem thm2_eig_Hm0_factor (d m c0 c1 : Int) :
    eigD d m 0 c0 c1 =
      (m - 1) * (m * (2 * (d - 1) * c0 - (2 * d - 1) * c1) - (2 * (d - 1) * c0 + c1)) := by
  unfold eigD
  have h1 : (1 - (m - 0) * (m - 0) : Int) = -(m - 1) * (m + 1) := by
    simp only [Int.sub_zero, Int.neg_mul, Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  have h2 : (2 * (d - 1) * (1 - m - 0) - 4 * m * 0 : Int) = -(m - 1) * (2 * (d - 1)) := by
    have h40 : 4 * m * 0 = 0 := by omega
    rw [h40, Int.sub_zero, Int.sub_zero, Int.neg_mul, Int.mul_comm (m - 1) (2 * (d - 1)), ← Int.mul_neg]
    apply congrArg (2 * (d - 1) * ·); omega
  rw [h1, h2]
  have h3 : ((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (-(m - 1) * (m + 1)) +
            (2 * c0 - c1) * (-(m - 1) * (2 * (d - 1))) =
            (m - 1) * (-(((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (m + 1)) -
                       (2 * c0 - c1) * (2 * (d - 1))) := by
    have ha : ((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (-(m - 1) * (m + 1)) =
              -((m - 1) * (((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (m + 1))) := by
      rw [Int.neg_mul, Int.mul_neg, Int.mul_left_comm]
    have hb : (2 * c0 - c1) * (-(m - 1) * (2 * (d - 1))) =
              -((m - 1) * ((2 * c0 - c1) * (2 * (d - 1)))) := by
      rw [Int.neg_mul, Int.mul_neg, Int.mul_left_comm]
    have hc : (m - 1) * (-(((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (m + 1)) -
                         (2 * c0 - c1) * (2 * (d - 1))) =
              -((m - 1) * (((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (m + 1))) -
              (m - 1) * ((2 * c0 - c1) * (2 * (d - 1))) := by
      rw [Int.mul_sub, Int.mul_neg]
    rw [ha, hb, hc]; omega
  rw [h3]
  apply congrArg ((m - 1) * ·)
  have h4 : -(((2 * d - 1) * c1 - 2 * (d - 1) * c0) * (m + 1)) - (2 * c0 - c1) * (2 * (d - 1)) =
            m * (2 * (d - 1) * c0 - (2 * d - 1) * c1) -
            (((2 * d - 1) * c1 - 2 * (d - 1) * c0) + (2 * c0 - c1) * (2 * (d - 1))) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm m (2 * (d - 1) * c0 - (2 * d - 1) * c1)]
    have hneg : (2 * (d - 1) * c0 - (2 * d - 1) * c1) * m =
                -(((2 * d - 1) * c1 - 2 * (d - 1) * c0) * m) := by
      rw [← Int.neg_mul]; apply congrArg (· * m); omega
    rw [hneg]; omega
  rw [h4, coeff_H00_id]

/-- Theorem 2(e): Explicit positive H_{m,0} eigenvalue witness below the lower endpoint. -/
theorem thm2_below_lower_witness (d c0 c1 : Int)
    (hd : 2 ≤ d) (hc0 : 0 < c0) (hc1 : 0 ≤ c1)
    (hbelow : (2 * d - 1) * c1 < 2 * (d - 1) * c0) :
    ∃ m : Int, 2 ≤ m ∧ 0 < eigD d m 0 c0 c1 := by
  let S := 2 * (d - 1) * c0 + c1
  let gap := 2 * (d - 1) * c0 - (2 * d - 1) * c1
  have hgap : 1 ≤ gap := by dsimp only [gap]; omega
  have hS : 0 < S := by
    have hpos : 0 < (d - 1) * c0 := Int.mul_pos (by omega) hc0
    have h2 : 2 * (d - 1) * c0 = 2 * ((d - 1) * c0) := Int.mul_assoc 2 (d - 1) c0
    dsimp only [S]; rw [h2]; omega
  refine ⟨S + 2, by omega, ?_⟩
  rw [thm2_eig_Hm0_factor]
  have h1 : 0 < (S + 2) - 1 := by omega
  have h2 : (S + 2) * 1 ≤ (S + 2) * gap := Int.mul_le_mul_of_nonneg_left hgap (by omega)
  have h3 : 0 < (S + 2) * gap - S := by omega
  exact Int.mul_pos h1 h3

/-- Theorem 2(f): At the lower endpoint, EVERY H_{p,q} (p+q >= 2) eigenvalue is strictly negative. -/
theorem thm2_lower_endpoint_neg (d p q c0 : Int)
    (hd : 2 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 2 ≤ p + q) (hc0 : 0 < c0) :
    eigD d p q ((2 * d - 1) * c0) (2 * (d - 1) * c0) < 0 := by
  unfold eigD
  have hA : (2 * d - 1) * (2 * (d - 1) * c0) - 2 * (d - 1) * ((2 * d - 1) * c0) = 0 := by
    rw [Int.mul_left_comm (2 * d - 1) (2 * (d - 1)) c0]
    omega
  rw [hA, Int.zero_mul, Int.zero_add]
  have hB : 2 * ((2 * d - 1) * c0) - 2 * (d - 1) * c0 = 2 * d * c0 := by
    rw [← Int.mul_assoc, ← Int.sub_mul]
    have : 2 * (2 * d - 1) - 2 * (d - 1) = 2 * d := by omega
    rw [this]
  rw [hB]
  have hBpos : 0 < 2 * d * c0 := Int.mul_pos (by omega) hc0
  have hterm : 2 * (d - 1) * (1 - p - q) - 4 * p * q < 0 := by
    have h1 : 2 * (d - 1) * (1 - p - q) ≤ 2 * (d - 1) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : 0 ≤ 4 * p * q := Int.mul_nonneg (by omega) hq
    omega
  exact Int.mul_neg_of_pos_of_neg hBpos hterm

/-- Helper polynomial identity: (2d - 1) * (2*(3d + 1)) - 2*(d - 1) * (4d + 1) = 4*d*(d + 1). -/
private theorem poly_upper_A (d : Int) :
    (2 * d - 1) * (2 * (3 * d + 1)) - 2 * (d - 1) * (4 * d + 1) = 4 * d * (d + 1) := by
  have h1 : (2 * d - 1) * (2 * (3 * d + 1)) = 12 * (d * d) - 2 * d - 2 := by
    have hstep : 2 * (3 * d + 1) = 6 * d + 2 := by omega
    rw [hstep, Int.sub_mul, Int.mul_add, Int.one_mul]
    have hsq : 2 * d * (6 * d) = 12 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_left_comm d 6 d, ← Int.mul_assoc]; rfl
    rw [hsq]; omega
  have h2 : 2 * (d - 1) * (4 * d + 1) = 8 * (d * d) - 6 * d - 2 := by
    rw [Int.mul_add, Int.mul_one]
    have hsq : 2 * (d - 1) * (4 * d) = 8 * (d * d) - 8 * d := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
      have : 2 * d * (4 * d) = 8 * (d * d) := by
        rw [Int.mul_assoc, Int.mul_left_comm d 4 d, ← Int.mul_assoc]; rfl
      rw [this]; omega
    rw [hsq]; omega
  have h3 : 4 * d * (d + 1) = 4 * (d * d) + 4 * d := by
    rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
  rw [h1, h2, h3]; omega

/-- Theorem 2(g): At the upper endpoint, EVERY H_{p,q} (p+q >= 2) eigenvalue is nonpositive. -/
theorem thm2_upper_endpoint_nonpos (d p q c0 : Int)
    (hd : 2 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 2 ≤ p + q) (hc0 : 0 < c0) :
    eigD d p q ((4 * d + 1) * c0) (2 * (3 * d + 1) * c0) ≤ 0 := by
  unfold eigD
  have hA : (2 * d - 1) * (2 * (3 * d + 1) * c0) - 2 * (d - 1) * ((4 * d + 1) * c0) =
            (4 * d * (d + 1)) * c0 := by
    have e1 : (2 * d - 1) * (2 * (3 * d + 1) * c0) = ((2 * d - 1) * (2 * (3 * d + 1))) * c0 :=
      (Int.mul_assoc _ _ _).symm
    have e2 : 2 * (d - 1) * ((4 * d + 1) * c0) = (2 * (d - 1) * (4 * d + 1)) * c0 :=
      (Int.mul_assoc _ _ _).symm
    rw [e1, e2, ← Int.sub_mul, poly_upper_A]
  have hB : 2 * ((4 * d + 1) * c0) - 2 * (3 * d + 1) * c0 = (2 * d) * c0 := by
    rw [← Int.mul_assoc, ← Int.sub_mul]
    have : 2 * (4 * d + 1) - 2 * (3 * d + 1) = 2 * d := by omega
    rw [this]
  rw [hA, hB]
  have hfacA : 4 * d * (d + 1) * c0 = (2 * d * c0) * (2 * (d + 1)) := by
    have h4 : 4 * d * (d + 1) = (2 * d) * (2 * (d + 1)) := by
      have : 4 * d = 2 * (2 * d) := by omega
      rw [this, Int.mul_assoc 2 (2 * d) (d + 1), Int.mul_left_comm 2 (2 * d) (d + 1)]
    rw [h4, Int.mul_right_comm (2 * d) (2 * (d + 1)) c0]
  rw [hfacA, Int.mul_assoc (2 * d * c0) (2 * (d + 1)), ← Int.mul_add]
  have hinner : 2 * (d + 1) * (1 - (p - q) * (p - q)) + (2 * (d - 1) * (1 - p - q) - 4 * p * q) =
                -2 * (d * ((p - q) * (p - q) + p + q - 2) + p * (p - 1) + q * (q - 1)) := by
    have h1 : 2 * (d + 1) * (1 - (p - q) * (p - q)) =
              2 * d * (1 - (p - q) * (p - q)) + 2 * (1 - (p - q) * (p - q)) := by
      have : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [this, Int.add_mul]
    have h2 : 2 * (d - 1) * (1 - p - q) =
              2 * d * (1 - p - q) - 2 * (1 - p - q) := by
      have : 2 * (d - 1) = 2 * d - 2 := by omega
      rw [this, Int.sub_mul]
    have hsq : (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : q * p = p * q := Int.mul_comm q p
      rw [this]; omega
    have h4pq : 4 * p * q = 4 * (p * q) := Int.mul_assoc 4 p q
    have hp1 : p * (p - 1) = p * p - p := by rw [Int.mul_sub, Int.mul_one]
    have hq1 : q * (q - 1) = q * q - q := by rw [Int.mul_sub, Int.mul_one]
    have hcomb : 2 * d * (1 - (p - q) * (p - q)) + 2 * d * (1 - p - q) =
                 -2 * (d * ((p - q) * (p - q) + p + q - 2)) := by
      rw [← Int.mul_add, ← Int.mul_assoc]
      have hneg : (-2) * d = -(2 * d) := Int.neg_mul 2 d
      rw [hneg, Int.neg_mul, ← Int.mul_neg]
      apply congrArg (2 * d * ·); omega
    have hrem : 2 * (1 - (p - q) * (p - q)) - 2 * (1 - p - q) - 4 * p * q =
                -2 * (p * (p - 1) + q * (q - 1)) := by
      rw [hsq, h4pq, hp1, hq1]; omega
    rw [h1, h2, Int.mul_add, Int.mul_add]
    omega
  rw [hinner]
  have hpos : 0 < 2 * d * c0 := Int.mul_pos (by omega) hc0
  have hsq : 0 ≤ (p - q) * (p - q) := int_sq_nonneg (p - q)
  have hd_nn : 0 ≤ d * ((p - q) * (p - q) + p + q - 2) :=
    Int.mul_nonneg (by omega) (by omega)
  have hp_nn : 0 ≤ p * (p - 1) :=
    if hp0 : p = 0 then by rw [hp0]; omega
    else Int.mul_nonneg hp (by omega)
  have hq_nn : 0 ≤ q * (q - 1) :=
    if hq0 : q = 0 then by rw [hq0]; omega
    else Int.mul_nonneg hq (by omega)
  have hneg : -2 * (d * ((p - q) * (p - q) + p + q - 2) + p * (p - 1) + q * (q - 1)) ≤ 0 := by
    omega
  exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg

/-- Theorem 2(h): Sufficiency throughout the entire spectral window
    2(d-1)/(2d-1) <= c1/c0 <= 2(3d+1)/(4d+1) for ALL p + q >= 2. -/
theorem thm2_window_sufficiency (d p q c0 c1 : Int)
    (hd : 2 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 2 ≤ p + q)
    (hlo : 2 * (d - 1) * c0 ≤ (2 * d - 1) * c1)
    (hhi : (4 * d + 1) * c1 ≤ 2 * (3 * d + 1) * c0) :
    eigD d p q c0 c1 ≤ 0 := by
  let a := 2 * (3 * d + 1) * c0 - (4 * d + 1) * c1
  let b := (2 * d - 1) * c1 - 2 * (d - 1) * c0
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hc0_id : a * (2 * d - 1) + b * (4 * d + 1) = 4 * d * (d + 1) * c0 := by
    dsimp only [a, b]
    rw [Int.sub_mul, Int.sub_mul]
    have h1 : (4 * d + 1) * c1 * (2 * d - 1) = (2 * d - 1) * c1 * (4 * d + 1) := by
      rw [Int.mul_right_comm, Int.mul_comm (4 * d + 1) (2 * d - 1), ← Int.mul_right_comm]
    have h2 : 2 * (3 * d + 1) * c0 * (2 * d - 1) - 2 * (d - 1) * c0 * (4 * d + 1) =
              4 * d * (d + 1) * c0 := by
      rw [Int.mul_right_comm (2 * (3 * d + 1)) c0 (2 * d - 1),
          Int.mul_right_comm (2 * (d - 1)) c0 (4 * d + 1), ← Int.sub_mul,
          Int.mul_comm (2 * (3 * d + 1)) (2 * d - 1), poly_upper_A]
    rw [h1]; omega
  have hc1_id : a * (2 * (d - 1)) + b * (2 * (3 * d + 1)) = 4 * d * (d + 1) * c1 := by
    dsimp only [a, b]
    rw [Int.sub_mul, Int.sub_mul]
    have h1 : 2 * (3 * d + 1) * c0 * (2 * (d - 1)) = 2 * (d - 1) * c0 * (2 * (3 * d + 1)) := by
      rw [Int.mul_right_comm, Int.mul_comm (2 * (3 * d + 1)) (2 * (d - 1)), ← Int.mul_right_comm]
    have h2 : (2 * d - 1) * c1 * (2 * (3 * d + 1)) - (4 * d + 1) * c1 * (2 * (d - 1)) =
              4 * d * (d + 1) * c1 := by
      rw [Int.mul_right_comm (2 * d - 1) c1 (2 * (3 * d + 1)),
          Int.mul_right_comm (4 * d + 1) c1 (2 * (d - 1)), ← Int.sub_mul,
          Int.mul_comm (4 * d + 1) (2 * (d - 1)), poly_upper_A]
    rw [h1]; omega
  have hlin : eigD d p q (a * (2 * d - 1) + b * (4 * d + 1)) (a * (2 * (d - 1)) + b * (2 * (3 * d + 1))) =
              a * eigD d p q (2 * d - 1) (2 * (d - 1)) + b * eigD d p q (4 * d + 1) (2 * (3 * d + 1)) :=
    eigD_linear d p q a b (2 * d - 1) (2 * (d - 1)) (4 * d + 1) (2 * (3 * d + 1))
  have hscaled : eigD d p q (4 * d * (d + 1) * c0) (4 * d * (d + 1) * c1) = (4 * d * (d + 1)) * eigD d p q c0 c1 := by
    have := eigD_linear d p q (4 * d * (d + 1)) 0 c0 c1 0 0
    simp only [Int.zero_mul, Int.add_zero] at this
    exact this
  rw [hc0_id, hc1_id, hscaled] at hlin
  have hlo_ep : eigD d p q (2 * d - 1) (2 * (d - 1)) < 0 := by
    have := thm2_lower_endpoint_neg d p q 1 hd hp hq hpq (by omega)
    simpa only [Int.mul_one] using this
  have hhi_ep : eigD d p q (4 * d + 1) (2 * (3 * d + 1)) ≤ 0 := by
    have := thm2_upper_endpoint_nonpos d p q 1 hd hp hq hpq (by omega)
    simpa only [Int.mul_one] using this
  have hterm1 : a * eigD d p q (2 * d - 1) (2 * (d - 1)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos ha (by omega)
  have hterm2 : b * eigD d p q (4 * d + 1) (2 * (3 * d + 1)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hb hhi_ep
  have hprod_le : (4 * d * (d + 1)) * eigD d p q c0 c1 ≤ 0 := by omega
  have h4dd : 0 < 4 * d * (d + 1) := Int.mul_pos (by omega) (by omega)
  if hle : eigD d p q c0 c1 ≤ 0 then exact hle
  else
    have hpos : 0 < eigD d p q c0 c1 := by omega
    have := Int.mul_pos h4dd hpos
    omega

/-! ### Theorem 3: Universal Complex Subspace Refutation & SU(2) Klain Identity -/

/-- Theorem 3(a): Universal complex Klain ratio c1 = 2 * c0 strictly violates
    the degree-2 upper spectral threshold in EVERY dimension d >= 1. -/
theorem thm3_complex_universal_violation (d c0 : Int) (hd : 1 ≤ d) (hc0 : 0 < c0) :
    0 < eigD d 1 1 c0 (2 * c0) := by
  rw [thm2_eig_H11_exact]
  have h1 : (4 * d + 1) * (2 * c0) - 2 * (3 * d + 1) * c0 = (2 * d) * c0 := by
    rw [← Int.mul_assoc, ← Int.sub_mul]
    have : (4 * d + 1) * 2 - 2 * (3 * d + 1) = 2 * d := by omega
    rw [this]
  rw [h1]
  exact Int.mul_pos (by omega) hc0

/-- Theorem 3(b): Exact rational polydisk deficit certificate (4 + pi)/8 < 1. -/
theorem thm3_polydisk_deficit_lt_one (piNum piDen : Int)
    (hpi : piNum < 4 * piDen) :
    4 * piDen + piNum < 8 * piDen := by
  omega

/-- Theorem 3(c): Exact SU(2) eigenvalue integral algebraic identity
    (1 - c)^2 + (1 + c)^2 = 2 * (1 + c^2). -/
theorem thm3_su2_integral_identity (c : Int) :
    (1 - c) * (1 - c) + (1 + c) * (1 + c) = 2 * (1 + c * c) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-! ### Theorem 4: Codimension-2 Subspaces E_theta (k = 2n - 2, n >= 2) -/

/-- Theorem 4(a): Exact equivalence of the codimension-2 (d = 2) spectral violation
    criterion with cos^2(theta) > (5n + 2) / (9n - 2). -/
theorem thm4_codim2_threshold_equiv (n tn td : Int) :
    eigD 2 1 1 ((2 * n - 1) * td - tn) (2 * (n - 1) * (td + tn)) =
      2 * ((9 * n - 2) * tn - (5 * n + 2) * td) := by
  rw [thm2_eig_H11_exact]
  have h1 : (4 * (2 : Int) + 1) = 9 := rfl
  have h2 : 2 * (3 * (2 : Int) + 1) = 14 := rfl
  rw [h1, h2]
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega

/-- Theorem 4(b): For every n >= 2, 5/9 < (5n + 2)/(9n - 2) < 1. -/
theorem thm4_codim2_bounds (n : Int) (hn : 2 ≤ n) :
    5 * (9 * n - 2) < 9 * (5 * n + 2) ∧ (5 * n + 2) < (9 * n - 2) := by
  constructor <;> omega

/-- Theorem 4(c): At n = 2, the codimension-2 threshold recovers 3/4 identically. -/
theorem thm4_codim2_recovers_n2 : 4 * (5 * (2 : Int) + 2) = 3 * (9 * (2 : Int) - 2) := by
  omega

/-! ### Theorem 5: Boundary Rigidity of All Isotropic & Lagrangian Subspaces -/

/-- Theorem 5: For EVERY n >= 2 and EVERY 2 <= k <= n, setting d = n - k + 2,
    the isotropic/Lagrangian section ratio c1/c0 = 2(n - k + 1)/(2(n - k) + 3)
    annihilates the Reeb-direction symbol (2d - 1)*c1 - 2(d - 1)*c0 identically. -/
theorem thm5_lagrangian_boundary_rigidity (n k : Int) (hkn : k ≤ n) :
    let d := n - k + 2
    2 ≤ d ∧
    2 * (d - 1) = 2 * (n - k + 1) ∧
    2 * d - 1 = 2 * (n - k) + 3 ∧
    (2 * d - 1) * (2 * (n - k + 1)) - 2 * (d - 1) * (2 * (n - k) + 3) = 0 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have h1 : 2 * (n - k + 2) - 1 = 2 * (n - k) + 3 := by omega
  have h2 : 2 * ((n - k + 2) - 1) = 2 * (n - k + 1) := by omega
  rw [h1, h2, Int.mul_comm]
  omega

/-! ### Theorem 6: All-Degree Spectral Cone, Pure-Basis Refutation, and Degree-3 Sharpening -/

/-- Theorem 6(a): Pure upper-index vanishing (c0 = 0, c1 > 0) violates H_{1,1} concavity
    for every d >= 2. -/
theorem thm6_pure_basis_c0_zero_fails (d c1 : Int) (hd : 2 ≤ d) (hc1 : 0 < c1) :
    0 < eigD d 1 1 0 c1 := by
  rw [thm2_eig_H11_exact]
  have h1 : 2 * (3 * d + 1) * 0 = 0 := Int.mul_zero _
  rw [h1, Int.sub_zero]
  exact Int.mul_pos (by omega) hc1

/-- Theorem 6(b): Pure lower-index vanishing (c0 > 0, c1 = 0) violates H_{2,0} concavity
    for every d >= 2. -/
theorem thm6_pure_basis_c1_zero_fails (d c0 : Int) (hd : 2 ≤ d) (hc0 : 0 < c0) :
    0 < eigD d 2 0 c0 0 := by
  rw [thm2_eig_Hm0_factor]
  have h1 : (2 * d - 1) * 0 = 0 := Int.mul_zero _
  rw [h1, Int.sub_zero, Int.add_zero]
  have h2 : 2 * (2 * (d - 1) * c0) - 2 * (d - 1) * c0 = 2 * (d - 1) * c0 := by omega
  have h3 : ((2 : Int) - 1) * (2 * (d - 1) * c0) = 2 * (d - 1) * c0 := by omega
  rw [h2, h3]
  exact Int.mul_pos (by omega) hc0

/-- Theorem 6(c): For every n, k, r with k - n <= r, the complement dimension
    d_r = n - k + r + 2 >= 2 and the spectral window satisfies
    0 < 2(d_r - 1)/(2d_r - 1) < 1 < 3/2 < 2(3d_r + 1)/(4d_r + 1) < 2. -/
theorem thm6_all_degree_window_bounds (n k r : Int) (hrkn : k - n ≤ r) :
    let d := n - k + r + 2
    2 ≤ d ∧
    0 < 2 * (d - 1) ∧
    2 * (d - 1) < 2 * d - 1 ∧
    3 * (4 * d + 1) < 2 * (2 * (3 * d + 1)) ∧
    2 * (3 * d + 1) < 2 * (4 * d + 1) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 6(d): For EVERY n >= 3, the degree-3 spectral necessary cone satisfies
    2(n - 2)/(2n - 3) < 6/5 < 4/3 < 3/2 < 2(3n - 2)/(4n - 3) < 31415/20000 (< pi/2). -/
theorem thm6_deg3_cone_ordering (n : Int) (hn : 3 ≤ n) :
    5 * (2 * (n - 2)) < 6 * (2 * n - 3) ∧
    3 * (6 : Int) < 5 * (4 : Int) ∧
    2 * (4 : Int) < 3 * (3 : Int) ∧
    3 * (4 * n - 3) < 2 * (2 * (3 * n - 2)) ∧
    20000 * (2 * (3 * n - 2)) < 31415 * (4 * n - 3) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 6(e): Exact degree-3 spectral upper endpoint equals 14/9 at n = 3
    and decreases strictly with n. -/
theorem thm6_deg3_upper_monotone (n : Int) :
    9 * (2 * (3 * (3 : Int) - 2)) = 14 * (4 * (3 : Int) - 3) ∧
    2 * (3 * (n + 1) - 2) * (4 * n - 3) < 2 * (3 * n - 2) * (4 * (n + 1) - 3) := by
  constructor
  · omega
  · have hL : 2 * (3 * (n + 1) - 2) * (4 * n - 3) =
              24 * (n * n) - 10 * n - 6 := by
      have s1 : 2 * (3 * (n + 1) - 2) = 6 * n + 2 := by omega
      rw [s1, Int.add_mul, Int.mul_sub, Int.mul_sub]
      have hsq : 6 * n * (4 * n) = 24 * (n * n) := by
        rw [Int.mul_assoc, Int.mul_left_comm n 4 n, ← Int.mul_assoc]; rfl
      rw [hsq]; omega
    have hR : 2 * (3 * n - 2) * (4 * (n + 1) - 3) =
              24 * (n * n) - 10 * n - 4 := by
      have s1 : 2 * (3 * n - 2) = 6 * n - 4 := by omega
      have s2 : 4 * (n + 1) - 3 = 4 * n + 1 := by omega
      rw [s1, s2, Int.sub_mul, Int.mul_add, Int.mul_add]
      have hsq : 6 * n * (4 * n) = 24 * (n * n) := by
        rw [Int.mul_assoc, Int.mul_left_comm n 4 n, ← Int.mul_assoc]; rfl
      rw [hsq]; omega
    rw [hL, hR]; omega

end UnitaryBM
