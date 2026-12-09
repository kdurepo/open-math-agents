import FormalConjectures.Millennium.PvsNP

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

theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by