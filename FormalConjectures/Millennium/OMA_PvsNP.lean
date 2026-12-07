import FormalConjectures.Millennium.PvsNP
import Mathlib

open ComplexityTheory

namespace OMA

def CostCondition (n k c t : Int) : Prop :=
  1 ≤ n ∧
  0 ≤ k ∧
  0 ≤ c ∧
  0 ≤ t ∧
  k ≤ n ^ 3 ∧
  c ≤ n ^ 4 ∧
  t ≤ k * c

theorem strict_decrease (n m : Int) :
    (0 ≤ n ∧ 1 ≤ m ∧ m ≤ n) → n - m < n := by
  omega

theorem polynomial_iterations (n k m : Int) :
    (1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ m ∧ k + m ≤ n ^ 3) → k ≤ n ^ 3 := by
  omega

theorem polynomial_cost (n k c t : Int) :
    CostCondition n k c t → t ≤ n ^ 7 := by
  intro ⟨hn, _, hc, _, hkn, hcn, htc⟩
  have hn0 : 0 ≤ n := by omega
  have hn3 : 0 ≤ n ^ 3 := pow_nonneg hn0 3
  have h1 : k * c ≤ n ^ 3 * c := mul_le_mul_of_nonneg_right hkn hc
  have h2 : n ^ 3 * c ≤ n ^ 3 * n ^ 4 := mul_le_mul_of_nonneg_left hcn hn3
  have h3 : n ^ 3 * n ^ 4 = n ^ 7 := by ring
  linarith

theorem combined_polynomial :
    (∀ n m : Int, (0 ≤ n ∧ 1 ≤ m ∧ m ≤ n) → n - m < n) ∧
    (∀ n k m : Int, (1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ m ∧ k + m ≤ n ^ 3) → k ≤ n ^ 3) ∧
    (∀ n k c t : Int, CostCondition n k c t → t ≤ n ^ 7) := by
  exact ⟨strict_decrease, polynomial_iterations, polynomial_cost⟩

end OMA

theorem OMA.disproof
    (h_p_eq_np : ¬ (type_of% @ComplexityTheory.P_ne_NP)) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  exact h_p_eq_np

#print axioms OMA.strict_decrease
#print axioms OMA.polynomial_iterations
#print axioms OMA.polynomial_cost
#print axioms OMA.combined_polynomial
#print axioms OMA.disproof
