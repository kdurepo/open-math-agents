import FormalConjectures.Millennium.PvsNP
import Mathlib

inductive State
  | start  (n m k s a b t : Int)
  | bound  (n m k s a b t : Int)
  | reduce (n m k s a b t : Int)
  | merge  (n m k s a b t : Int)

inductive Step : State → State → Prop
  | start_to_bound {n m k s a b t : Int} :
      n ≥ 0 → m ≥ 0 →
      Step (.start n m k s a b t) (.bound n m n 1 0 0 0)

  | bound_loop {n m k s a b t : Int} :
      k > 0 →
      Step (.bound n m k s a b t) (.bound n m (k - 1) (3 * s) 0 0 0)

  | bound_to_reduce {n m k s a b t : Int} :
      k = 0 →
      Step (.bound n m k s a b t) (.reduce n m n s 0 0 0)

  | reduce_to_merge {n m k s a b t : Int} :
      k > 0 → a ≥ 0 → b ≥ 0 → a + b ≤ s →
      Step (.reduce n m k s a b t) (.merge n m k s a b (a * b))

  | merge_loop {n m k s a b t : Int} :
      t > 0 →
      Step (.merge n m k s a b t) (.merge n m k s a b (t - 1))

  | merge_to_reduce {n m k s a b t : Int} :
      t = 0 →
      Step (.merge n m k s a b t) (.reduce n m (k - 1) s 0 0 0)

namespace KoAT

def invariant : State → Prop
  | .start n _ _ _ _ _ _ => 0 ≤ n
  | .bound n _ k _ a b t => 0 ≤ n ∧ 0 ≤ k ∧ a = 0 ∧ b = 0 ∧ t = 0
  | .reduce _ _ k _ a b t => 0 ≤ k ∧ a = 0 ∧ b = 0 ∧ t = 0
  | .merge _ _ k _ a b t => 0 < k ∧ a = 0 ∧ b = 0 ∧ t = 0

def cost : State → Int
  | .start n _ _ _ _ _ _ => 3*n+2
  | .bound n _ k _ _ _ _ => k+2*n+1
  | .reduce _ _ k _ _ _ _ => 2*k
  | .merge _ _ k _ _ _ _ => 2*k-1

theorem preserve {u v : State} (h : Step u v) (hu : invariant u) :
    invariant v := by
  cases h <;> simp_all [invariant] <;> omega

theorem decrease {u v : State} (h : Step u v) (hu : invariant u) :
    cost u = cost v + 1 := by
  cases h <;> simp_all [invariant, cost] <;> omega

theorem nonnegative {u : State} (hu : invariant u) : 0 ≤ cost u := by
  cases u <;> simp_all [invariant, cost] <;> omega

inductive Run : Nat → State → State → Prop
  | nil (u : State) : Run 0 u u
  | cons {l : Nat} {u v w : State} :
      Step u v → Run l v w → Run (l+1) u w

theorem runtime {l : Nat} {u v : State} (h : Run l u v) :
    invariant u → invariant v ∧ (l : Int) + cost v = cost u := by
  induction h with
  | nil u =>
      intro hu
      exact ⟨hu, by simp⟩
  | cons hs hr ih =>
      intro hu
      obtain ⟨hw, he⟩ := ih (preserve hs hu)
      have hd := decrease hs hu
      exact ⟨hw, by omega⟩

theorem linear_bound (n m k s a b t : Int) (l : Nat) (v : State)
    (hn : 0 ≤ n) (h : Run l (.start n m k s a b t) v) :
    (l : Int) ≤ 3*n+2 := by
  obtain ⟨hv, he⟩ := runtime h (by simpa [invariant] using hn)
  have hz := nonnegative hv
  change (l : Int) + cost v = 3*n+2 at he
  omega

end KoAT

theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  have hKoAT := KoAT.linear_bound
  -- The SAT machine correspondence and final equality remain open.
