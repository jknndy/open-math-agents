import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos687.SignedEndpoint

open Finset

/-- The discrete reciprocal minorant interpolates at the three positive
integer loads `1`, `r`, and `r+1`. -/
theorem occupied_quadratic (g r : ℕ) (hg : 1 ≤ g) :
    (1 : ℚ) / 2 +
      (((2 * (r : ℚ) + 2) * ((g : ℚ) - 1)) - ((g : ℚ) ^ 2 - (g : ℚ))) /
        (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2)) ≤ (g : ℚ) / ((g : ℚ) + 1) := by
  have hg0 : 0 < (g : ℚ) + 1 := by positivity
  have hr1 : 0 < (r : ℚ) + 1 := by positivity
  have hr2 : 0 < (r : ℚ) + 2 := by positivity
  have hi : (0 : ℚ) ≤ (g : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    linarith
  have hj : 0 ≤ ((g : ℚ) - (r : ℚ)) * ((g : ℚ) - (r : ℚ) - 1) := by
    by_cases h : g ≤ r
    · have ht : (g : ℚ) ≤ (r : ℚ) := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have ht : (r : ℚ) + 1 ≤ (g : ℚ) := by
        exact_mod_cast (show r + 1 ≤ g by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hid :
      (g : ℚ) / ((g : ℚ) + 1) -
        ((1 : ℚ) / 2 +
          ((2 * (r : ℚ) + 2) * ((g : ℚ) - 1) - ((g : ℚ) ^ 2 - (g : ℚ))) /
            (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2))) =
        (((g : ℚ) - 1) * (((g : ℚ) - (r : ℚ)) * ((g : ℚ) - (r : ℚ) - 1))) /
          (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2) * ((g : ℚ) + 1)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (mul_nonneg hi hj) (by positivity)

/-- Summation replaces the endpoint histogram by just the number
of occupied buckets, the load, and the squared load. -/
theorem occupied_moment_bound {ι : Type*} (T : Finset ι) (load : ι → ℕ) (r : ℕ)
    (hT : ∀ i ∈ T, 1 ≤ load i) :
    ((T.card : ℚ) / 2) +
      ((2 * (r : ℚ) + 2) * ((∑ i ∈ T, (load i : ℚ)) - (T.card : ℚ)) -
        ((∑ i ∈ T, (load i : ℚ) ^ 2) - (∑ i ∈ T, (load i : ℚ)))) /
          (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2)) ≤
      ∑ i ∈ T, (load i : ℚ) / ((load i : ℚ) + 1) := by
  calc
    _ = ∑ i ∈ T,
      ((1 : ℚ) / 2 +
        ((2 * (r : ℚ) + 2) * ((load i : ℚ) - 1) - ((load i : ℚ) ^ 2 - (load i : ℚ))) /
          (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2))) := by
      simp only [sum_add_distrib, sum_sub_distrib, ← Finset.sum_div,
        ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun i hi => occupied_quadratic (load i) r (hT i hi)

/-- High-load buckets can be paid a fixed credit instead of making
the signed certificate sensitive to their squared loads. -/
theorem capped_credit (g K : ℕ) (h : K ≤ g) :
    (K : ℚ) / ((K : ℚ) + 1) ≤ (g : ℚ) / ((g : ℚ) + 1) := by
  have hk : (0 : ℚ) < (K : ℚ) + 1 := by positivity
  have hg : (0 : ℚ) < (g : ℚ) + 1 := by positivity
  apply (div_le_div_iff₀ hk hg).mpr
  have ha : (K : ℚ) ≤ (g : ℚ) := by exact_mod_cast h
  linarith

end Erdos687.SignedEndpoint

#print axioms Erdos687.SignedEndpoint.occupied_quadratic
#print axioms Erdos687.SignedEndpoint.occupied_moment_bound
#print axioms Erdos687.SignedEndpoint.capped_credit
