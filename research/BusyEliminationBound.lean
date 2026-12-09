import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
Conditional research draft, not a completed OMA.disproof.

Original derivation:
  s_i ≤ C N^k
  T_E(s_i) = O(s_i^d)
  T(N) = O(N^(kd+1))
  SAT ∈ P
  P = NP (Cook–Levin).

The uniform size bound, actual elimination cost bound, full TM2
implementation, and Cook–Levin connection must be supplied.
The arithmetic below does not assert those hypotheses unconditionally.
-/

namespace BusyElimination

open ComplexityTheory

theorem elimination_time_bound
    (N C A k d : ℕ) (s t : ℕ → ℕ)
    (hs : ∀ i < N, s i ≤ C * N ^ k)
    (ht : ∀ i < N, t i ≤ A * (s i) ^ d) :
    (∑ i ∈ Finset.range N, t i) ≤
      (A * C ^ d) * N ^ (k * d + 1) := by
  calc
    (∑ i ∈ Finset.range N, t i) ≤
        ∑ i ∈ Finset.range N, A * (C * N ^ k) ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      exact (ht i h).trans
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (hs i h) d))
    _ = (A * C ^ d) * N ^ (k * d + 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_pow, ← pow_mul, pow_succ]
      ring

theorem sat_in_p_of_elimination
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT)
    (C A k d : ℕ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ N i, i < N → s N i ≤ C * N ^ k)
    (ht : ∀ N i, i < N → t N i ≤ A * (s N i) ^ d)
    (hTime : ∀ N, M.time N ≤ ∑ i ∈ Finset.range N, t N i) :
    SAT ∈ P := by
  change Nonempty (Turing.TM2ComputableInPolyTime
    (BitstringEncoding.bitEncode (α := List Bool))
    (BitstringEncoding.bitEncode (α := Bool)) SAT)
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := Polynomial.C (A * C ^ d) * Polynomial.X ^ (k * d + 1)
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  refine { toEvalsTo := hr.toEvalsTo, steps_le_m := ?_ }
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact le_trans hr.steps_le_m
    (le_trans (hTime _) (elimination_time_bound _ C A k d _ _ (hs _) (ht _)))

theorem conditional_disproof
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT)
    (C A k d : ℕ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ N i, i < N → s N i ≤ C * N ^ k)
    (ht : ∀ N i, i < N → t N i ≤ A * (s N i) ^ d)
    (hTime : ∀ N, M.time N ≤ ∑ i ∈ Finset.range N, t N i)
    (hCookLevin : SAT ∈ P → NP ⊆ P)
    (hPNP : P ⊆ NP) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  change ¬ (P ≠ NP)
  intro h
  exact h (Set.Subset.antisymm hPNP
    (hCookLevin (sat_in_p_of_elimination SAT M C A k d s t hs ht hTime)))

end BusyElimination
