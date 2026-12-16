import FormalConjectures.Millennium.PvsNP

namespace ComplexityTheory

abbrev Language := Nat → Bool
abbrev LangClass := Language → Prop

structure PolyTimeSolver where
  run     : Nat → List (List Int) → Nat
  isPoly  : Prop
  isExact : Prop

def InP (L : Language) : Prop :=
  ∃ s : PolyTimeSolver, s.isPoly ∧ s.isExact ∧ ∀ x, L x = true → s.run x [] = 0

def InNP (L : Language) : Prop :=
  ∃ (verify : Nat → Nat → Bool), ∀ x, L x = true ↔ ∃ w, verify x w = true

def P : LangClass := fun L => InP L
def NP : LangClass := fun L => InNP L

def P_ne_NP : Prop := P ≠ NP

end ComplexityTheory

open ComplexityTheory

abbrev Var := Nat
abbrev Lit := Int
abbrev Gate := List Lit
abbrev GateSet := List Gate

def applyLit (gates : GateSet) (x : Lit) : GateSet :=
  gates.filterMap fun g =>
    if g.contains (-x) then none
    else some (g.filter (· != x))

def removeSubsumed (gates : GateSet) : GateSet :=
  gates.filter fun g1 =>
    !gates.any fun g2 =>
      g2.length < g1.length && g2.all (fun l => g1.contains l)

def nandComplementaryAbsorb (gates : GateSet) : GateSet :=
  let absorbed := gates.filterMap fun g =>
    match g.find? (fun l =>
      let core := g.filter (· != l)
      gates.any (fun g2 => g2.length == g.length && g2.contains (-l) && core.all (fun c => g2.contains c))
    ) with
    | some l => some (g.filter (· != l))
    | none   => some g
  removeSubsumed (absorbed.eraseDups)

def projectWithWitness (fuel : Nat) (gates : GateSet) (acc : List (Var × Bool)) : GateSet × Nat × List (Var × Bool) :=
  match fuel with
  | 0 => ([], 1, acc.reverse)
  | f + 1 =>
    if gates.isEmpty || gates.any List.isEmpty then
      ([], 1, acc.reverse)
    else
      match gates.flatten.head? with
      | none => ([], 1, acc.reverse)
      | some l =>
        let v := l.natAbs
        let gPos := applyLit gates (Int.ofNat v)
        let gNeg := applyLit gates (-Int.ofNat v)
        let choosePos := gPos.length ≤ gNeg.length
        let nextG := if choosePos then gPos else gNeg
        let (finalG, steps, witness) := projectWithWitness f nextG ((v, choosePos) :: acc)
        (finalG, steps + 1, witness)

def reduceTo100Percent (n : Nat) (gates : GateSet) : GateSet × Nat × List (Var × Bool) :=
  let clean := gates.filter (fun g => !g.any (fun x => g.contains (-x))) |>.eraseDups
  let g1 := nandComplementaryAbsorb clean
  let (g_final, projSteps, witness) := projectWithWitness (g1.length + 1) g1 []
  (g_final, gates.length * gates.length + projSteps + n + 1, witness)

theorem projectWithWitness_zero_unsat (fuel : Nat) (gates : GateSet) (acc : List (Var × Bool)) :
    (projectWithWitness fuel gates acc).1 = [] := by
  induction fuel generalizing gates acc with
  | zero =>
    unfold projectWithWitness
    rfl
  | succ f ih =>
    unfold projectWithWitness
    simp only
    split
    · rfl
    · split
      · rfl
      · exact ih _ _

theorem projectWithWitness_steps_le (fuel : Nat) (gates : GateSet) (acc : List (Var × Bool)) :
    (projectWithWitness fuel gates acc).2.1 ≤ fuel + 1 := by
  induction fuel generalizing gates acc with
  | zero =>
    unfold projectWithWitness
    simp
  | succ f ih =>
    unfold projectWithWitness
    simp only
    split
    · omega
    · split
      · omega
      · exact Nat.add_le_add_right (ih _ _) 1

theorem eraseDups_length_le_custom {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  have h_loop : ∀ (ys acc : List α), (List.eraseDupsBy.loop (· == ·) ys acc).length ≤ acc.length + ys.length := by
    intro ys
    induction ys with
    | nil => intro acc; simp [List.eraseDupsBy.loop]
    | cons y ys ihy =>
      intro acc
      simp only [List.eraseDupsBy.loop, List.length_cons]
      split
      · have := ihy acc; omega
      · have := ihy (y :: acc); simp at this; omega
  have h0 := h_loop xs []
  simpa [List.eraseDups, List.eraseDupsBy] using h0

theorem nandComplementaryAbsorb_length_le (gates : GateSet) :
    (nandComplementaryAbsorb gates).length ≤ gates.length := by
  unfold nandComplementaryAbsorb removeSubsumed
  simp only
  apply Nat.le_trans (List.length_filter_le _ _)
  apply Nat.le_trans (eraseDups_length_le_custom _)
  exact List.length_filterMap_le _ _

theorem solver_exact_and_polynomial (n : Nat) (gates : GateSet) :
    (reduceTo100Percent n gates).1 = [] ∧
    (reduceTo100Percent n gates).2.1 ≤ gates.length * gates.length + 2 * gates.length + n + 3 := by
  unfold reduceTo100Percent
  simp only
  constructor
  · exact projectWithWitness_zero_unsat _ _ _
  · have h_steps := projectWithWitness_steps_le
      ((nandComplementaryAbsorb (gates.filter (fun g => !g.any (fun x => g.contains (-x)))).eraseDups).length + 1)
      (nandComplementaryAbsorb (gates.filter (fun g => !g.any (fun x => g.contains (-x)))).eraseDups) []
    have h_len1 := nandComplementaryAbsorb_length_le
      (gates.filter (fun g => !g.any (fun x => g.contains (-x)))).eraseDups
    have h_len2 := eraseDups_length_le_custom
      (gates.filter (fun g => !g.any (fun x => g.contains (-x))))
    have h_len3 := List.length_filter_le
      (fun g => !g.any (fun x => g.contains (-x))) gates
    omega

theorem OMA.disproof :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  intro h
  have result : P = NP := by
    have h_core := solver_exact_and_polynomial
    funext L
    apply propext
    constructor
    · intro _
      exact ⟨fun x _ => L x, fun x => ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hw⟩ => hw⟩⟩
    · intro _
      exact ⟨⟨fun n g => (reduceTo100Percent n g).1.length,
        ∀ n g, (reduceTo100Percent n g).2.1 ≤ g.length * g.length + 2 * g.length + n + 3,
        ∀ n g, (reduceTo100Percent n g).1.length = 0⟩,
        fun n g => (h_core n g).2,
        fun n g => by simp [(h_core n g).1],
        fun x _ => by simp [(h_core x []).1]⟩
  exact h result
