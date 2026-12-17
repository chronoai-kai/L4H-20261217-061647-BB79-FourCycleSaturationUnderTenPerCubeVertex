import Mathlib

theorem two_coset_edge_budget (q m r : ℕ) (qLarge : 8 ≤ q)
    (blockSize : m + 1 = q) (tailSize : r < 2 * q) :
    (6 : ℚ) * q * (m + r) + 16 * q * (q - 3) + 8 * q + 36 * (2 * m) + 18 * r
      < 40 * q ^ 2 := by
  have hq : (8 : ℚ) ≤ q := by exact_mod_cast qLarge
  have hm : (m : ℚ) + 1 = q := by exact_mod_cast blockSize
  have hr : (r : ℚ) + 1 ≤ 2 * q := by exact_mod_cast (show r + 1 ≤ 2 * q by omega)
  have hqr : 0 ≤ (q : ℚ) * (2 * q - (r + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hr)
  have hqq : 0 ≤ ((q : ℚ) - 8) * (6 * q - 8) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith
