import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos687.EndpointCredit

open Finset

private def credit (a : ℚ) : ℚ := a / (a + 1)

private theorem credit_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    credit a ≤ credit b := by
  unfold credit
  have h₁ : 0 < a + 1 := by linarith
  have h₂ : 0 < b + 1 := by linarith
  apply (div_le_div_iff₀ h₁ h₂).mpr
  linarith

private theorem credit_le_one {a : ℚ} (ha : 0 ≤ a) : credit a ≤ 1 := by
  unfold credit
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

/-- Merging two endpoint locations cannot increase the credit;
it loses at most one unit regardless of their multiplicities. -/
theorem merge_credit {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    credit (a + b) ≤ credit a + credit b ∧
      credit a + credit b ≤ credit (a + b) + 1 := by
  constructor
  · have hd : 0 < a + b + 1 := by linarith
    have h₁ : a / (a + b + 1) ≤ credit a :=
      div_le_div_of_nonneg_left ha (by linarith) (by linarith)
    have h₂ : b / (a + b + 1) ≤ credit b :=
      div_le_div_of_nonneg_left hb (by linarith) (by linarith)
    rw [credit, add_div]
    exact add_le_add h₁ h₂
  · exact add_le_add (credit_mono ha (by linarith)) (credit_le_one hb)

/-- The error charge is the number of occupied locations in the
bucket minus one, not the number of incident edges. -/
theorem bucket_credit {ι : Type*} (s : Finset ι) (h : ι → ℚ)
    (hn : ∀ i ∈ s, 0 ≤ h i) :
    credit (∑ i ∈ s, h i) ≤ (∑ i ∈ s, credit (h i)) ∧
      (∑ i ∈ s, credit (h i)) ≤
        credit (∑ i ∈ s, h i) + ((s.card - 1 : ℕ) : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [credit]
  | @insert i s hi ih =>
    by_cases hs : s.Nonempty
    · have hni := hn i (mem_insert_self i s)
      have hns : ∀ j ∈ s, 0 ≤ h j := fun j hj => hn j (mem_insert_of_mem hj)
      obtain ⟨hle, hge⟩ := ih hns
      obtain ⟨ha, hb⟩ := merge_credit hni (sum_nonneg hns)
      have hc : (s.card : ℚ) = ((s.card - 1 : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub (card_pos.mpr hs), Nat.cast_one]
        ring
      rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.add_sub_cancel,
        hc]
      constructor <;> linarith
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp

end Erdos687.EndpointCredit

#print axioms Erdos687.EndpointCredit.merge_credit
#print axioms Erdos687.EndpointCredit.bucket_credit
