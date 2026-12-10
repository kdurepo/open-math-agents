import FormalConjectures.Wikipedia.BrocardConjecture
import Mathlib

/-! Split the interval between consecutive prime squares at their product.
Each hypothesis bounds the prime count in one disjoint interval. -/
namespace OMA.R_Brocard_brocard_conjecture_R4

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let p := n.nth Nat.Prime
    let q := (n+1).nth Nat.Prime
    (!decide (2 ≤ ((Ioo (p^2) (p*q)).filter Nat.Prime).card)) = false

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let p := n.nth Nat.Prime
    let q := (n+1).nth Nat.Prime
    (!decide (2 ≤ ((Ioo (p*q) (q^2)).filter Nat.Prime).card)) = false

theorem main : H1 → H2 → type_of% @Brocard.brocard_conjecture := by
  intro h1 h2 n hn
  let p := n.nth Nat.Prime
  let q := (n+1).nth Nat.Prime
  let A := (Ioo (p^2) (p*q)).filter Nat.Prime
  let B := (Ioo (p*q) (q^2)).filter Nat.Prime
  let C := (Ioo (p^2) (q^2)).filter Nat.Prime
  change 4 ≤ C.card
  have hpq : p ≤ q :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hl : p^2 ≤ p*q := by
    simpa [pow_two] using Nat.mul_le_mul_left p hpq
  have hr : p*q ≤ q^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right q hpq
  have ha : 2 ≤ A.card := by
    have h := h1 n hn
    change (!decide (2 ≤ A.card)) = false at h
    simpa using h
  have hb : 2 ≤ B.card := by
    have h := h2 n hn
    change (!decide (2 ≤ B.card)) = false at h
    simpa using h
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A, B, mem_filter, mem_Ioo] at hx hy
    exact (not_lt_of_ge (le_of_lt hy.1.1)) hx.1.2
  have hsub : A ∪ B ⊆ C := by
    intro x hx
    simp only [mem_union, A, B, C, mem_filter, mem_Ioo] at hx ⊢
    rcases hx with ⟨⟨hlo,hhi⟩,hp⟩ | ⟨⟨hlo,hhi⟩,hp⟩
    · exact ⟨⟨hlo,lt_of_lt_of_le hhi hr⟩,hp⟩
    · exact ⟨⟨lt_of_le_of_lt hl hlo,hhi⟩,hp⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

end OMA.R_Brocard_brocard_conjecture_R4
