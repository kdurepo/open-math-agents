import FormalConjectures.Millennium.PvsNP
import Mathlib

/-! Research adapter for the original KoAT transition model. The machine simulation remains an explicit obligation. No P = NP proof is asserted. -/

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

namespace KoAT

/-- A supplied simulation of machine time by the original transition system
transfers its linear transition bound. The simulation is not established here. -/
theorem machine_time_bound
    (L : ComplexityTheory.DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (hRun : ∀ n : Nat, ∃ v : State,
      Run (M.time n) (.start (n : Int) 0 0 0 0 0 0) v) :
    ∀ n : Nat, M.time n ≤ 3*n+2 := by
  intro n
  obtain ⟨v, hv⟩ := hRun n
  have h := linear_bound (n : Int) 0 0 0 0 0 0 (M.time n) v (by positivity) hv
  exact_mod_cast h

/-- Conditional adapter to the pinned definition of polynomial time. -/
theorem machine_in_P
    (L : ComplexityTheory.DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (hRun : ∀ n : Nat, ∃ v : State,
      Run (M.time n) (.start (n : Int) 0 0 0 0 0 0) v) :
    L ∈ ComplexityTheory.P := by
  change Nonempty (Turing.TM2ComputableInPolyTime
    (BitstringEncoding.bitEncode (α := List Bool))
    (BitstringEncoding.bitEncode (α := Bool)) L)
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := Polynomial.C 3 * Polynomial.X + Polynomial.C 2
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  refine { toEvalsTo := hr.toEvalsTo, steps_le_m := ?_ }
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  exact le_trans hr.steps_le_m (machine_time_bound L M hRun _)

/-- Two CNFs on one variable, each with two clauses. -/
def positiveCNF (x : Bool) : Bool := x && (x || !x)
def contradictoryCNF (x : Bool) : Bool := x && !x

theorem positive_sat : ∃ x : Bool, positiveCNF x = true := by
  exact ⟨true, rfl⟩

theorem contradictory_unsat : ¬ ∃ x : Bool, contradictoryCNF x = true := by
  rintro ⟨x, hx⟩
  cases x <;> simp [contradictoryCNF] at hx

/-- An output depending only on the initial variable and clause counts
cannot distinguish these two inputs. -/
theorem no_counts_only_decider (out : Nat → Nat → Bool)
    (hpos : out 1 2 = true ↔ ∃ x : Bool, positiveCNF x = true)
    (hneg : out 1 2 = true ↔ ∃ x : Bool, contradictoryCNF x = true) :
    False := by
  exact contradictory_unsat (hneg.mp (hpos.mpr positive_sat))

end KoAT
