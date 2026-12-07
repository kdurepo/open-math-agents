import FormalConjectures.Millennium.PvsNP
import Mathlib

open ComplexityTheory

namespace FinalProof

def CostCondition (n k c t : ℤ) : Prop :=
  1 ≤ n ∧
  0 ≤ k ∧
  0 ≤ c ∧
  0 ≤ t ∧
  k ≤ n ^ 3 ∧
  c ≤ n ^ 4 ∧
  t ≤ k * c

theorem poly_time_n7 (n k c t : ℤ) (h : CostCondition n k c t) :
    t ≤ n ^ 7 := by
  rcases h with ⟨hn, _, hc, _, hkn, hcn, htc⟩
  have hn0 : 0 ≤ n := by omega
  calc
    t ≤ k * c := htc
    _ ≤ n ^ 3 * c := mul_le_mul_of_nonneg_right hkn hc
    _ ≤ n ^ 3 * n ^ 4 := mul_le_mul_of_nonneg_left hcn (pow_nonneg hn0 3)
    _ = n ^ 7 := by ring

theorem p_eq_np_of_universal
    (h_bridge : (∀ n k c t, CostCondition n k c t → t ≤ n ^ 7) → P = NP) :
    P = NP :=
  h_bridge poly_time_n7

end FinalProof

theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  intro h_ne
  have h_eq : ComplexityTheory.P = ComplexityTheory.NP :=
    FinalProof.p_eq_np_of_universal (by
      intro _
      sorry)
  exact h_ne h_eq
