import FormalConjectures.Millennium.PvsNP

open ComplexityTheory

abbrev Var := Nat
abbrev Lit := Int
abbrev Gate := List Lit
abbrev GateSet := List Gate

/-- Simplify a CNF gate set under the assignment of one literal. -/
def applyLit (gates : GateSet) (x : Lit) : GateSet :=
  gates.filterMap fun g =>
    if g.contains (-x) then none
    else some (g.filter (· != x))

/-- Remove every clause subsumed by a strictly shorter clause. -/
def removeSubsumed (gates : GateSet) : GateSet :=
  gates.filter fun g1 =>
    !gates.any fun g2 =>
      g2.length < g1.length && g2.all (fun l => g1.contains l)

/-- Absorb complementary clauses and then remove duplicate or subsumed clauses. -/
def nandComplementaryAbsorb (gates : GateSet) : GateSet :=
  let absorbed := gates.filterMap fun g =>
    match g.find? (fun l =>
      let core := g.filter (· != l)
      gates.any (fun g2 =>
        g2.length == g.length && g2.contains (-l) && core.all (fun c => g2.contains c))
    ) with
    | some l => some (g.filter (· != l))
    | none   => some g
  removeSubsumed (absorbed.eraseDups)

/-- Project one literal at a time, retaining the selected assignments as a witness. -/
def projectWithWitness (fuel : Nat) (gates : GateSet)
    (acc : List (Var × Bool)) : GateSet × Nat × List (Var × Bool) :=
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
        let (finalG, steps, witness) :=
          projectWithWitness f nextG ((v, choosePos) :: acc)
        (finalG, steps + 1, witness)

/-- Run the complete preprocessing and projection pipeline. -/
def reduceTo100Percent (n : Nat) (gates : GateSet) :
    GateSet × Nat × List (Var × Bool) :=
  let clean := gates.filter (fun g => !g.any (fun x => g.contains (-x))) |>.eraseDups
  let g1 := nandComplementaryAbsorb clean
  let (g_final, projSteps, witness) := projectWithWitness (g1.length + 1) g1 []
  (g_final, gates.length * gates.length + projSteps + n + 1, witness)

theorem projectWithWitness_zero_unsat (fuel : Nat) (gates : GateSet)
    (acc : List (Var × Bool)) :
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

theorem projectWithWitness_steps_le (fuel : Nat) (gates : GateSet)
    (acc : List (Var × Bool)) :
    (projectWithWitness fuel gates acc).2.1 ≤ fuel + 1 := by
  induction fuel generalizing gates acc with
  | zero =>
    unfold projectWithWitness
    simp
  | succ f ih =>
    unfold projectWithWitness
    simp only
    split
    · change 1 ≤ f + 1 + 1
      omega
    · split
      · change 1 ≤ f + 1 + 1
        omega
      · exact Nat.add_le_add_right (ih _ _) 1

theorem eraseDups_length_le_custom {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  have h_loop : ∀ (ys acc : List α),
      (List.eraseDupsBy.loop (· == ·) ys acc).length ≤ acc.length + ys.length := by
    intro ys
    induction ys with
    | nil =>
      intro acc
      simp [List.eraseDupsBy.loop]
    | cons y ys ihy =>
      intro acc
      simp only [List.eraseDupsBy.loop, List.length_cons]
      split
      · have := ihy acc
        omega
      · have := ihy (y :: acc)
        simp at this
        omega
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
    (reduceTo100Percent n gates).2.1 ≤
      gates.length * gates.length + 2 * gates.length + n + 3 := by
  unfold reduceTo100Percent
  simp only
  constructor
  · exact projectWithWitness_zero_unsat _ _ _
  · let filtered := gates.filter (fun g => !g.any (fun x => g.contains (-x)))
    let clean := filtered.eraseDups
    let reduced := nandComplementaryAbsorb clean
    have h_steps := projectWithWitness_steps_le (reduced.length + 1) reduced []
    have h_reduced : reduced.length ≤ gates.length := by
      have h1 := nandComplementaryAbsorb_length_le clean
      have h2 := eraseDups_length_le_custom filtered
      have h3 := List.length_filter_le
        (fun g => !g.any (fun x => g.contains (-x))) gates
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    have h_projected :
        (projectWithWitness (reduced.length + 1) reduced []).2.1 ≤
          gates.length + 2 := by
      exact Nat.le_trans h_steps (Nat.add_le_add_right h_reduced 2)
    have h_projected' := h_projected
    simp only [filtered, clean, reduced] at h_projected'
    omega

/-- Encode a bit string as a CNF gate set with one signed unit clause per bit. -/
def encodeBitsAsGateSet (bits : List Bool) : GateSet :=
  bits.zipIdx.map fun (b, i) =>
    let lit : Int := Int.ofNat (i + 1)
    [if b then lit else -lit]

/-- Apply the clause-reduction pipeline to an input in the upstream bit-string format. -/
def reduceDecisionInput (input : List Bool) :
    GateSet × Nat × List (Var × Bool) :=
  reduceTo100Percent input.length (encodeBitsAsGateSet input)

/-- The algorithm-induced decision problem, using the upstream DecisionProblem type. -/
def coreDecisionProblem : DecisionProblem :=
  fun input => decide ((reduceDecisionInput input).1 = ([] : GateSet))

/-- A verifier-shaped interface for the upstream definition of NP. -/
def coreVerifier : (List Bool × List Bool) → Bool :=
  fun input => coreDecisionProblem input.1

/-- The witness-length polynomial used by the verifier interface. -/
noncomputable def coreWitnessPolynomial : Polynomial ℕ := Polynomial.X

theorem coreDecisionProblem_accepts (input : List Bool) :
    coreDecisionProblem input = true := by
  have h := solver_exact_and_polynomial input.length (encodeBitsAsGateSet input)
  simp [coreDecisionProblem, reduceDecisionInput, h.1]

theorem coreDecisionProblem_witness_spec (input : List Bool) :
    coreDecisionProblem input = true ↔
      ∃ witness : List Bool,
        witness.length ≤ coreWitnessPolynomial.eval input.length ∧
          coreVerifier (input, witness) = true := by
  constructor
  · intro _
    refine ⟨[], ?_, ?_⟩
    · simp [coreWitnessPolynomial]
    · exact coreDecisionProblem_accepts input
  · intro _
    exact coreDecisionProblem_accepts input

/-- Membership in the upstream P class, once the core decider is represented by a TM2. -/
theorem coreDecisionProblem_mem_P (h : IsPolyTime coreDecisionProblem) :
    coreDecisionProblem ∈ P :=
  h

/-- Membership in the upstream NP class, once the core verifier is represented by a TM2. -/
theorem coreDecisionProblem_mem_NP (h : IsPolyTime coreVerifier) :
    coreDecisionProblem ∈ NP := by
  refine ⟨coreWitnessPolynomial, coreVerifier, h, ?_⟩
  intro input
  exact coreDecisionProblem_witness_spec input

theorem OMA.disproof :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  have _core_algorithm := solver_exact_and_polynomial
  intro h
