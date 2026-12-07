import FormalConjectures.Millennium.PvsNP
import Mathlib

/-! Integrated SAT research: original declarations, with imports consolidated. -/

/- Source: research/StructuralPNP.lean; blob 7b99722611ee487fe39b57e3930e3d14b5a06f5e -/

namespace StructuralPNP
open ComplexityTheory

/-- Exact disjoint decomposition by the empty word and the two first-bit cases. -/
def count : Nat → (List Bool → Bool) → Nat
  | 0, R => if R [] then 1 else 0
  | n + 1, R =>
    (if R [] then 1 else 0) +
      count n (fun w => R (false :: w)) +
      count n (fun w => R (true :: w))

theorem count_split (n : Nat) (R : List Bool → Bool) :
    count (n + 1) R =
      (if R [] then 1 else 0) +
      count n (fun w => R (false :: w)) +
      count n (fun w => R (true :: w)) := rfl

theorem count_pos (n : Nat) (R : List Bool → Bool) :
    0 < count n R ↔ ∃ w : List Bool, w.length ≤ n ∧ R w = true := by
  induction n generalizing R with
  | zero =>
    constructor
    · intro h
      refine ⟨[], by simp, ?_⟩
      cases hR : R [] <;> simp [count, hR] at h ⊢
    · rintro ⟨w, hw, hR⟩
      have hw' : w = [] := by
        cases w with
        | nil => rfl
        | cons b w => simp at hw
      subst w
      simp [count, hR]
  | succ n ih =>
    have hroot : 0 < (if R [] then 1 else 0 : Nat) ↔ R [] = true := by
      cases h : R [] <;> simp [h]
    have hfalse := ih (fun w => R (false :: w))
    have htrue := ih (fun w => R (true :: w))
    rw [count_split]
    constructor
    · intro h
      have hcases :
          0 < (if R [] then 1 else 0 : Nat) ∨
          0 < count n (fun w => R (false :: w)) ∨
          0 < count n (fun w => R (true :: w)) := by omega
      rcases hcases with h | h | h
      · exact ⟨[], by simp, hroot.mp h⟩
      · obtain ⟨w, hw, hr⟩ := hfalse.mp h
        exact ⟨false :: w, by simp only [List.length_cons]; omega, hr⟩
      · obtain ⟨w, hw, hr⟩ := htrue.mp h
        exact ⟨true :: w, by simp only [List.length_cons]; omega, hr⟩
    · rintro ⟨w, hw, hr⟩
      cases w with
      | nil =>
        have h := hroot.mpr hr
        omega
      | cons b w =>
        simp only [List.length_cons] at hw
        have hlen : w.length ≤ n := by omega
        cases b with
        | false =>
          have h := hfalse.mpr ⟨w, hlen, hr⟩
          omega
        | true =>
          have h := htrue.mpr ⟨w, hlen, hr⟩
          omega

/-- The unresolved computational requirement, stated in the original Turing-machine model. -/
def UniversalPolyDecision : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w))))

/-- Exact witness decision is enough; a bound on the cost is not inferred from exactness. -/
theorem np_subset_p (h : UniversalPolyDecision) : NP ⊆ P := by
  intro L hL
  rcases hL with ⟨p, R, hpoly, hR⟩
  have heq : L = (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w)))) := by
    funext x
    have hi : (L x = true) ↔ 0 < count (p.eval x.length) (fun w => R (x, w)) := by
      rw [count_pos]
      exact hR x
    by_cases hl : L x = true
    · have hp := hi.mp hl
      simp [hl, hp]
    · have hp : ¬ 0 < count (p.eval x.length) (fun w => R (x, w)) :=
        fun hp => hl (hi.mpr hp)
      have hf : L x = false := by
        cases hb : L x <;> simp_all
      simp [hf, hp]
  change IsPolyTime L
  rw [heq]
  exact h p R hpoly

/-- Conditional bridge only; neither hypothesis is introduced as an axiom. -/
theorem conditional_collapse (hPN : P ⊆ NP) (h : UniversalPolyDecision) :
    P = NP := le_antisymm hPN (np_subset_p h)

/-- Complete bounded witness enumeration, used only as a specification. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: ((words n).map (fun w => false :: w) ++
                    (words n).map (fun w => true :: w))

theorem count_exact (n : Nat) (R : List Bool → Bool) :
    count n R = (words n).countP R := by
  induction n generalizing R with
  | zero => simp [count, words]
  | succ n ih =>
    simp only [count, words, List.countP_cons, List.countP_append,
      List.countP_map, Function.comp_def]
    rw [ih, ih]
    omega

/-- A finite residual-state machine: equal states share all suffix computations. -/
def accepts {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (s : Fin k) (w : List Bool) : Bool :=
  out (w.foldl step s)

/-- Materialized dynamic programming table; each layer is built once. -/
def table {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) : Nat → Vector Nat k
  | 0 => Vector.ofFn (fun s => if out s then 1 else 0)
  | n + 1 =>
    let prev := table step out n
    Vector.ofFn (fun s =>
      (if out s then 1 else 0) +
      prev[(step s false).val] + prev[(step s true).val])

theorem table_correct {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (n : Nat) (s : Fin k) :
    (table step out n)[s.val] = count n (accepts step out s) := by
  induction n generalizing s with
  | zero =>
    cases hs : out s <;> simp [table, count, accepts, hs]
  | succ n ih =>
    simp only [table, Vector.getElem_ofFn, count]
    change (if out s then 1 else 0) +
      (table step out n)[(step s false).val] +
      (table step out n)[(step s true).val] =
      (if out s then 1 else 0) +
      count n (accepts step out (step s false)) +
      count n (accepts step out (step s true))
    rw [ih, ih]

theorem table_decision {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (n : Nat) (s : Fin k) :
    0 < (table step out n)[s.val] ↔
      ∃ w : List Bool, w.length ≤ n ∧ accepts step out s w = true := by
  rw [table_correct, count_pos]

/-- Number of table cells evaluated (not a Turing-machine time bound). -/
def cells (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => cells k n + k

theorem cells_exact (k n : Nat) : cells k n = k * (n + 1) := by
  induction n with
  | zero => simp [cells]
  | succ n ih => simp only [cells, ih, Nat.mul_succ]

/-- Uncompressed enumeration evaluates one node for each bounded word. -/
def treeNodes : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + 2 * treeNodes n

theorem treeNodes_exact (n : Nat) : treeNodes n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [treeNodes, pow_succ]
    omega

/-- The universal computational requirement is precisely NP contained in P. -/
theorem universal_iff : UniversalPolyDecision ↔ NP ⊆ P := by
  constructor
  · exact np_subset_p
  · intro h p R hp
    let D : DecisionProblem := fun x =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w)))
    have hD : D ∈ NP := by
      refine ⟨p, R, hp, fun x => ?_⟩
      change (decide (0 < count (p.eval x.length) (fun w => R (x, w))) = true) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
      rw [decide_eq_true_eq, count_pos]
    exact h hD

/-- Equality of the two halves is a CNF of two binary clauses per bit. -/
def equalityCNF {m : Nat} (a b : Fin m → Bool) : Prop :=
  ∀ i, ((!a i || b i) && (a i || !b i)) = true

theorem equality_cnf_iff {m : Nat} (a b : Fin m → Bool) :
    equalityCNF a b ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := h i
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h
    subst b
    intro i
    cases ha : a i <;> simp [ha]

/-- Exact count of the diagonal assignments, without enumerating pairs. -/
theorem equality_count (m : Nat) :
    Nat.card {p : (Fin m → Bool) × (Fin m → Bool) // p.1 = p.2} = 2 ^ m := by
  let e : {p : (Fin m → Bool) × (Fin m → Bool) // p.1 = p.2} ≃
      (Fin m → Bool) :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨(a, a), rfl⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        change a = b at h
        subst b
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- A deterministic residual state cannot merge two different prefixes of
    the equality language when every first-half bit precedes the second half. -/
theorem fixed_order_state_lower (m k : Nat)
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k)
    (h : ∀ a b : Fin m → Bool,
      accepts step out s (List.ofFn a ++ List.ofFn b) = decide (a = b)) :
    2 ^ m ≤ k := by
  let e : (Fin m → Bool) → Fin k := fun a => (List.ofFn a).foldl step s
  have hinj : Function.Injective e := by
    intro a b hab
    change (List.ofFn a).foldl step s = (List.ofFn b).foldl step s at hab
    have hself : accepts step out s (List.ofFn a ++ List.ofFn a) = true := by
      rw [h]
      simp
    have hcross : accepts step out s (List.ofFn b ++ List.ofFn a) = true := by
      simp only [accepts, List.foldl_append] at hself ⊢
      rw [← hab]
      exact hself
    have hba : decide (b = a) = true := (h b a).symm.trans hcross
    exact (of_decide_eq_true hba).symm
  simpa using Fintype.card_le_of_injective e hinj

/-- The preceding lower bound applies directly to the verified two-literal CNF. -/
theorem fixed_order_cnf_lower (m k : Nat)
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k)
    (h : ∀ a b : Fin m → Bool,
      accepts step out s (List.ofFn a ++ List.ofFn b) = true ↔ equalityCNF a b) :
    2 ^ m ≤ k := by
  apply fixed_order_state_lower m k step out s
  intro a b
  have hi := (h a b).trans (equality_cnf_iff a b)
  by_cases he : a = b
  · have ht := hi.mpr he
    calc
      accepts step out s (List.ofFn a ++ List.ofFn b) = true := ht
      _ = decide (a = b) := (decide_eq_true he).symm
  · have hf : accepts step out s (List.ofFn a ++ List.ofFn b) = false := by
      cases hv : accepts step out s (List.ofFn a ++ List.ofFn b)
      · rfl
      · exact False.elim (he (hi.mp hv))
    simp [hf, he]

theorem fixed_order_cells_lower (m k : Nat)
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k)
    (h : ∀ a b : Fin m → Bool,
      accepts step out s (List.ofFn a ++ List.ofFn b) = true ↔ equalityCNF a b) :
    2 ^ m * (2 * m + 1) ≤ cells k (2 * m) := by
  rw [cells_exact]
  exact Nat.mul_le_mul_right _ (fixed_order_cnf_lower m k step out s h)




/-- Exact independent-component decomposition for arbitrary finite model spaces. -/
theorem independent_count {A B : Type} [Finite A] [Finite B]
    (P : A → Prop) (Q : B → Prop) :
    Nat.card {z : A × B // P z.1 ∧ Q z.2} =
      Nat.card {a : A // P a} * Nat.card {b : B // Q b} := by
  let e : {z : A × B // P z.1 ∧ Q z.2} ≃
      ({a : A // P a} × {b : B // Q b}) :=
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
      invFun := fun z => ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
      left_inv := by rintro ⟨⟨a, b⟩, ha, hb⟩; rfl
      right_inv := by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- An unconstrained block of m Boolean variables multiplies the count by 2^m. -/
theorem free_block_count {A : Type} [Finite A] (P : A → Prop) (m : Nat) :
    Nat.card {z : A × (Fin m → Bool) // P z.1} =
      Nat.card {a : A // P a} * 2 ^ m := by
  let e : {z : A × (Fin m → Bool) // P z.1} ≃
      ({a : A // P a} × (Fin m → Bool)) :=
    { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
      left_inv := by rintro ⟨⟨a, b⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨a, h⟩, b⟩; rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

open scoped BigOperators

/-- Independent weighted factors multiply; no complexity assumption. -/
theorem independent_weighted {A B : Type} [Fintype A] [Fintype B]
    (f : A → Nat) (g : B → Nat) :
    (∑ a : A, ∑ b : B, f a * g b) =
      (∑ a : A, f a) * (∑ b : B, g b) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Shared separator variables are summed only once, with exact local products. -/
theorem separator_weighted {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (f : S → A → Nat) (g : S → B → Nat) :
    (∑ s : S, ∑ a : A, ∑ b : B, f s a * g s b) =
      ∑ s : S, (∑ a : A, f s a) * (∑ b : B, g s b) := by
  apply Finset.sum_congr rfl
  intro s _
  exact independent_weighted (f s) (g s)

/-- Exact weighted elimination of a local block. Factors outside the block remain. -/
theorem eliminate_weighted {A B : Type} [Fintype A] [Fintype B]
    (f : A → Nat) (g : A → B → Nat) :
    (∑ a : A, ∑ b : B, f a * g a b) =
      ∑ a : A, f a * (∑ b : B, g a b) := by
  simp only [Finset.mul_sum]


/-- Replacing a verifier by an equivalent residual on the bounded domain
    preserves its exact count, without a runtime hypothesis. -/
theorem bounded_count_congr (n : Nat) (R S : List Bool → Bool)
    (h : ∀ w, w.length ≤ n → R w = S w) :
    count n R = count n S := by
  induction n generalizing R S with
  | zero =>
    have h0 := h [] (by simp)
    simp only [count, h0]
  | succ n ih =>
    have h0 := h [] (by simp)
    have hf : count n (fun w => R (false :: w)) =
        count n (fun w => S (false :: w)) := by
      apply ih
      intro w hw
      apply h
      simp only [List.length_cons]
      omega
    have ht : count n (fun w => R (true :: w)) =
        count n (fun w => S (true :: w)) := by
      apply ih
      intro w hw
      apply h
      simp only [List.length_cons]
      omega
    simp only [count, h0, hf, ht]

/-- The exact bounded witness count is at most the number of visited tree nodes. -/
theorem count_le_tree (n : Nat) (R : List Bool → Bool) :
    count n R ≤ treeNodes n := by
  induction n generalizing R with
  | zero => cases h : R [] <;> simp [count, treeNodes, h]
  | succ n ih =>
    have hf := ih (fun w => R (false :: w))
    have ht := ih (fun w => R (true :: w))
    have h0 : (if R [] then 1 else 0 : Nat) ≤ 1 := by
      cases h : R [] <;> simp [h]
    simp only [count, treeNodes]
    omega

/-- If an all-zero transcript is sufficient to certify that an arbitrary
    black-box predicate has no satisfying input, every input must be queried.
    This does not apply to algorithms that inspect the formula structure. -/
theorem zero_certificate_full {A : Type} [Fintype A] [DecidableEq A]
    (Q : Finset A)
    (h : ∀ f : A → Bool, (∀ a ∈ Q, f a = false) → ¬ ∃ a, f a = true) :
    Q = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  by_contra ha
  let f : A → Bool := fun b => decide (b = a)
  have hz : ∀ b ∈ Q, f b = false := by
    intro b hb
    have hba : b ≠ a := by
      intro he
      exact ha (he ▸ hb)
    simp [f, hba]
  exact h f hz ⟨a, by simp [f]⟩

theorem oracle_zero_query_lower (m : Nat) (Q : Finset (Fin m → Bool))
    (h : ∀ f : (Fin m → Bool) → Bool,
      (∀ a ∈ Q, f a = false) → ¬ ∃ a, f a = true) :
    Q.card = 2 ^ m := by
  rw [zero_certificate_full Q h]
  simp


/-- A clause is a disjunction of signed variables. -/
abbrev RClause (V : Type) := List (V × Bool)

def clauseHolds {V : Type} (a : V → Bool) (c : RClause V) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

def cnfHolds {V : Type} (a : V → Bool) (F : List (RClause V)) : Prop :=
  ∀ c ∈ F, clauseHolds a c

theorem clause_append_iff {V : Type} (a : V → Bool) (c d : RClause V) :
    clauseHolds a (c ++ d) ↔ clauseHolds a c ∨ clauseHolds a d := by
  constructor
  · rintro ⟨l, hl, hv⟩
    rcases List.mem_append.mp hl with hc | hd
    · exact Or.inl ⟨l, hc, hv⟩
    · exact Or.inr ⟨l, hd, hv⟩
  · rintro (⟨l, hl, hv⟩ | ⟨l, hl, hv⟩)
    · exact ⟨l, List.mem_append.mpr (Or.inl hl), hv⟩
    · exact ⟨l, List.mem_append.mpr (Or.inr hl), hv⟩

/-- Davis–Putnam elimination: keep neutral clauses and resolve opposite pivot signs.
    F, P, N contain the neutral clauses and the positive/negative pivot tails. -/
def resolveBlocks {V : Type} (F P N : List (RClause V)) : List (RClause V) :=
  F ++ P.flatMap (fun p => N.map (fun n => p ++ n))

theorem resolve_blocks_correct {V : Type} (a : V → Bool)
    (F P N : List (RClause V)) :
    cnfHolds a (resolveBlocks F P N) ↔
      ∃ b : Bool, cnfHolds a F ∧
        (∀ c ∈ P, b = true ∨ clauseHolds a c) ∧
        (∀ c ∈ N, b = false ∨ clauseHolds a c) := by
  classical
  constructor
  · intro h
    have hf : cnfHolds a F := by
      intro c hc
      exact h c (List.mem_append.mpr (Or.inl hc))
    by_cases hp : cnfHolds a P
    · exact ⟨false, hf, fun c hc => Or.inr (hp c hc), fun _ _ => Or.inl rfl⟩
    · have hn : cnfHolds a N := by
        intro n hn
        by_contra hnot
        apply hp
        intro p hp'
        have hm : p ++ n ∈ resolveBlocks F P N := by
          apply List.mem_append.mpr
          right
          apply List.mem_flatMap.mpr
          exact ⟨p, hp', List.mem_map.mpr ⟨n, hn, rfl⟩⟩
        rcases (clause_append_iff a p n).mp (h _ hm) with hs | hs
        · exact hs
        · exact False.elim (hnot hs)
      exact ⟨true, hf, fun _ _ => Or.inl rfl, fun c hc => Or.inr (hn c hc)⟩
  · rintro ⟨b, hf, hp, hn⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hf c hc
    · obtain ⟨p, hp', hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hc
      apply (clause_append_iff a p n).mpr
      cases b with
      | false =>
        rcases hp p hp' with hb | hb
        · contradiction
        · exact Or.inl hb
      | true =>
        rcases hn n hn' with hb | hb
        · contradiction
        · exact Or.inr hb

/-- A single elimination generates one resolvent for each opposite-sign pair.
    This is a clause-count bound, not a bound on the full repeated algorithm. -/
theorem cross_clause_length {V : Type} (P N : List (RClause V)) :
    (P.flatMap (fun p => N.map (fun n => p ++ n))).length =
      P.length * N.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.succ_mul]
    omega

theorem resolve_blocks_size {V : Type} (F P N : List (RClause V)) :
    (resolveBlocks F P N).length = F.length + P.length * N.length := by
  simp only [resolveBlocks, List.length_append, cross_clause_length]

/-- Satisfiability after existentially eliminating the pivot. -/
theorem resolve_blocks_sat {V : Type} (F P N : List (RClause V)) :
    (∃ a : V → Bool, cnfHolds a (resolveBlocks F P N)) ↔
      ∃ (a : V → Bool) (b : Bool), cnfHolds a F ∧
        (∀ c ∈ P, b = true ∨ clauseHolds a c) ∧
        (∀ c ∈ N, b = false ∨ clauseHolds a c) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (resolve_blocks_correct a F P N).mp ha
    exact ⟨a, b, hb⟩
  · rintro ⟨a, b, hb⟩
    exact ⟨a, (resolve_blocks_correct a F P N).mpr ⟨b, hb⟩⟩


/-- Repeated weighted projection, with arbitrary residual functions.
    Each step eliminates one bit, including all its multiplicities. -/
def projectBits : Nat → (List Bool → Nat) → List Bool → Nat
  | 0, f, t => f t
  | n + 1, f, t =>
    projectBits n (fun w => f (false :: w) + f (true :: w)) t

/-- Reference enumeration over exactly n bits. -/
def sumBits : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n + 1, f =>
    sumBits n (fun w => f (false :: w)) +
    sumBits n (fun w => f (true :: w))

theorem sumBits_add (n : Nat) (f g : List Bool → Nat) :
    sumBits n (fun w => f w + g w) = sumBits n f + sumBits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits, ih]
    omega

theorem projectBits_exact (n : Nat) (f : List Bool → Nat) (t : List Bool) :
    projectBits n f t = sumBits n (fun w => f (w ++ t)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [projectBits, ih, sumBits, List.cons_append]
    exact sumBits_add n (fun w => f (false :: (w ++ t)))
      (fun w => f (true :: (w ++ t)))

theorem sumBits_pos (n : Nat) (f : List Bool → Nat) :
    0 < sumBits n f ↔ ∃ w, w.length = n ∧ 0 < f w := by
  induction n generalizing f with
  | zero =>
    simp only [sumBits]
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨w, hw, h⟩
      cases w with
      | nil => exact h
      | cons b w => simp at hw
  | succ n ih =>
    simp only [sumBits]
    constructor
    · intro h
      have hs : 0 < sumBits n (fun w => f (false :: w)) ∨
          0 < sumBits n (fun w => f (true :: w)) := by omega
      rcases hs with h | h
      · obtain ⟨w, hw, hp⟩ := (ih _).mp h
        exact ⟨false :: w, by simp [hw], hp⟩
      · obtain ⟨w, hw, hp⟩ := (ih _).mp h
        exact ⟨true :: w, by simp [hw], hp⟩
    · rintro ⟨w, hw, hp⟩
      cases w with
      | nil => simp at hw
      | cons b w =>
        have hw' : w.length = n := by simp at hw; omega
        cases b with
        | false =>
          have h := (ih (fun w => f (false :: w))).mpr ⟨w, hw', hp⟩
          omega
        | true =>
          have h := (ih (fun w => f (true :: w))).mpr ⟨w, hw', hp⟩
          omega

/-- Complete exact-length witness decision via repeated weighted elimination. -/
theorem projectBits_decision (n : Nat) (R : List Bool → Bool) :
    0 < projectBits n (fun w => if R w then 1 else 0) [] ↔
      ∃ w, w.length = n ∧ R w = true := by
  rw [projectBits_exact, sumBits_pos]
  simp only [List.append_nil]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    cases hr : R w <;> simp_all
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, by simp [h]⟩

/-- Exact number of base-weight evaluations in the unfused expansion.
    A short symbolic term is not by itself an efficient evaluation. -/
def projectionLeaves : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * projectionLeaves n

theorem projectionLeaves_exact (n : Nat) : projectionLeaves n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [projectionLeaves, ih, pow_succ]
    omega

/-- The polynomial-time obligation is a computational theorem, not an
    extensional correctness theorem. This transports any genuine bound. -/
theorem exact_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool) (D : List Bool → Bool)
    (hD : IsPolyTime D)
    (h : ∀ x, D x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  have he : D = (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
    funext x
    have hx := (h x).trans (count_pos (p.eval x.length) (fun w => R (x,w))).symm
    by_cases hd : D x = true
    · have hc := hx.mp hd
      simp [hd, hc]
    · have hc : ¬ 0 < count (p.eval x.length) (fun w => R (x,w)) :=
        fun hp => hd (hx.mpr hp)
      have hf : D x = false := by
        cases hb : D x <;> simp_all
      simp [hf, hc]
  rw [← he]
  exact hD

/-! Executable elimination on arbitrary finite CNFs over natural-number variables.
The algorithm has no structural promise on the input. Correctness is distinct
from the cost of materializing the residual clauses. -/

def dropPivot (v : Nat) (c : RClause Nat) : RClause Nat :=
  c.filter (fun l => decide (l.1 ≠ v))

def restrictCNF (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    List (RClause Nat) :=
  (F.filter (fun c => decide ((v,b) ∉ c))).map (dropPivot v)

theorem clause_update_iff (a : Nat → Bool) (v : Nat) (b : Bool)
    (c : RClause Nat) :
    clauseHolds (Function.update a v b) c ↔
      (v,b) ∈ c ∨ clauseHolds a (dropPivot v c) := by
  constructor
  · rintro ⟨⟨u,s⟩, hu, hs⟩
    by_cases h : u = v
    · subst u
      have hbs : b = s := by simpa using hs
      subst s
      exact Or.inl hu
    · right
      exact ⟨(u,s), by simp [dropPivot, hu, h],
        by simpa [Function.update_of_ne h] using hs⟩
  · rintro (h | ⟨⟨u,s⟩, hu, hs⟩)
    · exact ⟨(v,b), h, by simp⟩
    · have hu' : (u,s) ∈ c ∧ u ≠ v := by
        simpa [dropPivot] using hu
      exact ⟨(u,s), hu'.1, by simpa [Function.update_of_ne hu'.2] using hs⟩

theorem restrict_cnf_correct (a : Nat → Bool) (v : Nat) (b : Bool)
    (F : List (RClause Nat)) :
    cnfHolds a (restrictCNF v b F) ↔ cnfHolds (Function.update a v b) F := by
  constructor
  · intro h c hc
    apply (clause_update_iff a v b c).mpr
    by_cases hm : (v,b) ∈ c
    · exact Or.inl hm
    · right
      apply h
      apply List.mem_map.mpr
      exact ⟨c, by simp [hc, hm], rfl⟩
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hd' : d ∈ F ∧ (v,b) ∉ d := by simpa using hd
    exact ((clause_update_iff a v b d).mp (h d hd'.1)).resolve_left hd'.2

def eliminateCNF (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  resolveBlocks [] (restrictCNF v false F) (restrictCNF v true F)

theorem eliminate_cnf_pointwise (a : Nat → Bool) (v : Nat)
    (F : List (RClause Nat)) :
    cnfHolds a (eliminateCNF v F) ↔
      ∃ b : Bool, cnfHolds (Function.update a v b) F := by
  unfold eliminateCNF
  rw [resolve_blocks_correct]
  constructor
  · rintro ⟨b, _, hp, hn⟩
    cases b with
    | false =>
      refine ⟨false, (restrict_cnf_correct a v false F).mp ?_⟩
      intro c hc
      simpa using hp c hc
    | true =>
      refine ⟨true, (restrict_cnf_correct a v true F).mp ?_⟩
      intro c hc
      simpa using hn c hc
  · rintro ⟨b,h⟩
    cases b with
    | false =>
      exact ⟨false, by simp [cnfHolds],
        fun c hc => Or.inr ((restrict_cnf_correct a v false F).mpr h c hc),
        fun _ _ => Or.inl rfl⟩
    | true =>
      exact ⟨true, by simp [cnfHolds], fun _ _ => Or.inl rfl,
        fun c hc => Or.inr ((restrict_cnf_correct a v true F).mpr h c hc)⟩

theorem eliminate_cnf_sat (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (eliminateCNF v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := (eliminate_cnf_pointwise a v F).mp ha
    exact ⟨Function.update a v b,hb⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(eliminate_cnf_pointwise a v F).mpr ⟨a v,?_⟩⟩
    simpa using ha

def boundedCNF (n : Nat) (F : List (RClause Nat)) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, l.1 < n

theorem restrict_cnf_bound (n : Nat) (b : Bool) (F : List (RClause Nat))
    (h : boundedCNF (n+1) F) :
    boundedCNF n (restrictCNF n b F) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hd' : d ∈ F := (List.mem_filter.mp hd).1
  have hl' : l ∈ d ∧ l.1 ≠ n := by simpa [dropPivot] using hl
  have hb := h d hd' l hl'.1
  omega

theorem eliminate_cnf_bound (n : Nat) (F : List (RClause Nat))
    (h : boundedCNF (n+1) F) : boundedCNF n (eliminateCNF n F) := by
  intro c hc l hl
  have hc' : c ∈ (restrictCNF n false F).flatMap
      (fun p => (restrictCNF n true F).map (fun q => p ++ q)) := by
    simpa [eliminateCNF, resolveBlocks] using hc
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hl with hpl | hql
  · exact restrict_cnf_bound n false F h p hp l hpl
  · exact restrict_cnf_bound n true F h q hq l hql

def solveCNF : Nat → List (RClause Nat) → Bool
  | 0, F => F.isEmpty
  | n+1, F => solveCNF n (eliminateCNF n F)

theorem solve_cnf_correct (n : Nat) (F : List (RClause Nat))
    (h : boundedCNF n F) :
    solveCNF n F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction n generalizing F with
  | zero =>
    cases F with
    | nil => simp [solveCNF, cnfHolds]
    | cons c F =>
      constructor
      · simp [solveCNF]
      · rintro ⟨a,ha⟩
        obtain ⟨l,hl,_⟩ := ha c (by simp)
        have hh := h c (by simp) l hl
        omega
  | succ n ih =>
    rw [solveCNF, ih _ (eliminate_cnf_bound n F h), eliminate_cnf_sat]

def clauseBound : RClause Nat → Nat
  | [] => 0
  | l::ls => max (l.1+1) (clauseBound ls)

def formulaBound : List (RClause Nat) → Nat
  | [] => 0
  | c::cs => max (clauseBound c) (formulaBound cs)

theorem clause_bound_correct (c : RClause Nat) (l : Nat × Bool)
    (h : l ∈ c) : l.1 < clauseBound c := by
  induction c with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst l
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih ht) (Nat.le_max_right _ _)

theorem formula_bound_correct (F : List (RClause Nat)) :
    boundedCNF (formulaBound F) F := by
  induction F with
  | nil => simp [boundedCNF]
  | cons c cs ih =>
    intro d hd l hl
    rcases List.mem_cons.mp hd with he | ht
    · subst d
      exact Nat.lt_of_lt_of_le (clause_bound_correct c l hl) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih d ht l hl) (Nat.le_max_right _ _)

def generalSAT (F : List (RClause Nat)) : Bool :=
  solveCNF (formulaBound F) F

/-- No size, width, satisfiability, symmetry, or polynomial-time assumption. -/
theorem general_sat_correct (F : List (RClause Nat)) :
    generalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  solve_cnf_correct _ _ (formula_bound_correct F)

theorem general_unsat_correct (F : List (RClause Nat)) :
    generalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F := by
  have h := general_sat_correct F
  cases he : generalSAT F <;> simp_all

theorem eliminate_cnf_size (v : Nat) (F : List (RClause Nat)) :
    (eliminateCNF v F).length =
      (restrictCNF v false F).length * (restrictCNF v true F).length := by
  simp [eliminateCNF, resolve_blocks_size]


/-! General SAT: eliminate only opposite-sign pivot clauses, retaining neutral
clauses once. Drop tautologies containing both pivot signs, deduplicate the
residual, and visit only variables occurring in the original input.
No polynomial bound for arbitrary SAT is asserted. -/

def dpNeutral (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  (F.filter fun c => decide ((v,true) ∉ c ∧ (v,false) ∉ c)).map (dropPivot v)

def dpSide (v : Nat) (s : Bool) (F : List (RClause Nat)) : List (RClause Nat) :=
  (F.filter fun c => decide ((v,s) ∈ c ∧ (v,!s) ∉ c)).map (dropPivot v)

def dpRaw (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  resolveBlocks (dpNeutral v F) (dpSide v true F) (dpSide v false F)

theorem dp_raw_pointwise (a : Nat → Bool) (v : Nat) (F : List (RClause Nat)) :
    cnfHolds a (dpRaw v F) ↔
      ∃ b : Bool, cnfHolds (Function.update a v b) F := by
  unfold dpRaw
  rw [resolve_blocks_correct]
  constructor
  · rintro ⟨b,hz,hp,hn⟩
    refine ⟨b, ?_⟩
    intro c hc
    apply (clause_update_iff a v b c).mpr
    by_cases ht : (v,true) ∈ c
    · by_cases hf : (v,false) ∈ c
      · left
        cases b
        · exact hf
        · exact ht
      · have hm : dropPivot v c ∈ dpSide v true F := by
          unfold dpSide
          exact List.mem_map.mpr ⟨c, by simp [hc,ht,hf], rfl⟩
        rcases hp _ hm with hb | hs
        · exact Or.inl (by simpa [hb] using ht)
        · exact Or.inr hs
    · by_cases hf : (v,false) ∈ c
      · have hm : dropPivot v c ∈ dpSide v false F := by
          unfold dpSide
          exact List.mem_map.mpr ⟨c, by simp [hc,ht,hf], rfl⟩
        rcases hn _ hm with hb | hs
        · exact Or.inl (by simpa [hb] using hf)
        · exact Or.inr hs
      · right
        apply hz
        unfold dpNeutral
        exact List.mem_map.mpr ⟨c, by simp [hc,ht,hf], rfl⟩
  · rintro ⟨b,h⟩
    refine ⟨b, ?_, ?_, ?_⟩
    · intro c hc
      unfold dpNeutral at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have hd' : d ∈ F ∧ ((v,true) ∉ d ∧ (v,false) ∉ d) := by simpa using hd
      have hh := (clause_update_iff a v b d).mp (h d hd'.1)
      cases b
      · exact hh.resolve_left hd'.2.2
      · exact hh.resolve_left hd'.2.1
    · intro c hc
      unfold dpSide at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have hd' : d ∈ F ∧ ((v,true) ∈ d ∧ (v,false) ∉ d) := by simpa using hd
      cases b
      · exact Or.inr (((clause_update_iff a v false d).mp (h d hd'.1)).resolve_left hd'.2.2)
      · exact Or.inl rfl
    · intro c hc
      unfold dpSide at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have hd' : d ∈ F ∧ ((v,false) ∈ d ∧ (v,true) ∉ d) := by simpa using hd
      cases b
      · exact Or.inl rfl
      · exact Or.inr (((clause_update_iff a v true d).mp (h d hd'.1)).resolve_left hd'.2.2)

def dpClean (F : List (RClause Nat)) : List (RClause Nat) :=
  (F.map List.eraseDups).eraseDups

theorem dp_clean_correct (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (dpClean F) ↔ cnfHolds a F := by
  constructor
  · intro h c hc
    have hm : c.eraseDups ∈ dpClean F := by
      unfold dpClean
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨l,hl,hv⟩ := h _ hm
    exact ⟨l, List.mem_eraseDups.mp hl, hv⟩
  · intro h c hc
    unfold dpClean at hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    obtain ⟨l,hl,hv⟩ := h d hd
    exact ⟨l, List.mem_eraseDups.mpr hl, hv⟩

def dpEliminate (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  dpClean (dpRaw v F)

theorem dp_eliminate_sat (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (dpEliminate v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a,ha⟩
    have hr := (dp_clean_correct a (dpRaw v F)).mp ha
    obtain ⟨b,hb⟩ := (dp_raw_pointwise a v F).mp hr
    exact ⟨Function.update a v b,hb⟩
  · rintro ⟨a,ha⟩
    refine ⟨a, (dp_clean_correct a (dpRaw v F)).mpr ?_⟩
    exact (dp_raw_pointwise a v F).mpr ⟨a v, by simpa using ha⟩

/-- Exact number of clauses before deduplication, including neutral clauses once. -/
theorem dp_raw_size (v : Nat) (F : List (RClause Nat)) :
    (dpRaw v F).length = (dpNeutral v F).length +
      (dpSide v true F).length * (dpSide v false F).length :=
  resolve_blocks_size _ _ _

theorem dp_eliminate_cover (v : Nat) (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ v::vs) :
    ∀ c ∈ dpEliminate v F, ∀ l ∈ c, l.1 ∈ vs := by
  have group (p : RClause Nat → Bool) (d : RClause Nat)
      (hd : d ∈ (F.filter p).map (dropPivot v)) :
      ∀ l ∈ d, l.1 ∈ vs := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    intro l hl
    have hl' : l ∈ e ∧ l.1 ≠ v := by simpa [dropPivot] using hl
    rcases List.mem_cons.mp (h e (List.mem_filter.mp he).1 l hl'.1) with hv | hv
    · exact False.elim (hl'.2 hv)
    · exact hv
  intro c hc l hl
  unfold dpEliminate dpClean at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  have hl' : l ∈ d := List.mem_eraseDups.mp hl
  unfold dpRaw resolveBlocks at hd
  rcases List.mem_append.mp hd with hz | hcross
  · exact group _ d hz l hl'
  · obtain ⟨p,hpos,hm⟩ := List.mem_flatMap.mp hcross
    obtain ⟨q,hneg,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hl' with hpl | hql
    · exact group _ p hpos l hpl
    · exact group _ q hneg l hql

def dpSolve : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F =>
    if [] ∈ F then false else dpSolve vs (dpEliminate v F)

theorem dp_solve_correct (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ vs) :
    dpSolve vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil =>
    cases F with
    | nil => simp [dpSolve, cnfHolds]
    | cons c cs =>
      constructor
      · simp [dpSolve]
      · rintro ⟨a,ha⟩
        obtain ⟨l,hl,_⟩ := ha c (by simp)
        have hh := h c (by simp) l hl
        simp at hh
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [dpSolve, he, hn]
    · rw [dpSolve, if_neg he, ih _ (dp_eliminate_cover v vs F h), dp_eliminate_sat]

def generalSATReduced (F : List (RClause Nat)) : Bool :=
  dpSolve ((F.flatMap fun c => c.map Prod.fst).eraseDups) F

/-- General finite CNF, no width or variable-number restriction. -/
theorem general_sat_reduced_correct (F : List (RClause Nat)) :
    generalSATReduced F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  apply dp_solve_correct
  intro c hc l hl
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem general_sat_reduced_agrees (F : List (RClause Nat)) :
    generalSATReduced F = generalSAT F := by
  have h := (general_sat_reduced_correct F).trans (general_sat_correct F).symm
  cases hr : generalSATReduced F <;> cases hg : generalSAT F <;> simp_all


/-! ## End-to-end execution cost of the existing solver

Unit-cost list-operation accounting model. The clause and literal visits,
materialized output slots, and left-hand append copies are charged.
This is not a claim of an exact CPU time or a TM2 polynomial-time theorem.
Numeric variable indices must also be charged by their encoded bit lengths
when translating this model to a bit-cost machine. -/

def cnfMass (F : List (RClause Nat)) : Nat :=
  (F.map (fun c => c.length + 1)).sum

def eliminationWork (v : Nat) (F : List (RClause Nat)) : Nat :=
  let P := restrictCNF v false F
  let N := restrictCNF v true F
  1 + 4 * cnfMass F + (P.length + 1) * (N.length + 1) +
    N.length * cnfMass P

/-- Accumulate the work of every elimination in the actual recursion. -/
def solveWork : Nat → List (RClause Nat) → Nat
  | 0, _ => 1
  | n+1, F => eliminationWork n F + solveWork n (eliminateCNF n F)

/-- Include the initial scan computing the variable-index bound. -/
def totalSATWork (F : List (RClause Nat)) : Nat :=
  1 + cnfMass F + solveWork (formulaBound F) F

theorem restrict_length_le (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    (restrictCNF v b F).length ≤ F.length := by
  simp only [restrictCNF, List.length_map]
  exact List.length_filter_le _ _

theorem elimination_length_le_square (v : Nat) (F : List (RClause Nat)) :
    (eliminateCNF v F).length ≤ F.length * F.length := by
  rw [eliminate_cnf_size]
  exact Nat.mul_le_mul (restrict_length_le v false F) (restrict_length_le v true F)

theorem elimination_work_ge_output (v : Nat) (F : List (RClause Nat)) :
    (eliminateCNF v F).length ≤ eliminationWork v F := by
  rw [eliminate_cnf_size]
  unfold eliminationWork
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem solve_work_ge_steps (n : Nat) (F : List (RClause Nat)) :
    n + 1 ≤ solveWork n F := by
  induction n generalizing F with
  | zero => simp [solveWork]
  | succ n ih =>
    have h := ih (eliminateCNF n F)
    simp only [solveWork, eliminationWork]
    omega

def peakEliminationWork : Nat → List (RClause Nat) → Nat
  | 0, _ => 0
  | n+1, F => max (eliminationWork n F)
      (peakEliminationWork n (eliminateCNF n F))

/-- Entire loop cost is at most number of iterations times peak step work,
    plus the final empty-list check. No promise on the peak is assumed. -/
theorem solve_work_le_peak (n : Nat) (F : List (RClause Nat)) :
    solveWork n F ≤ 1 + n * peakEliminationWork n F := by
  induction n generalizing F with
  | zero => simp [solveWork]
  | succ n ih =>
    let G := eliminateCNF n F
    let A := eliminationWork n F
    let B := peakEliminationWork n G
    have h : solveWork n G ≤ 1 + n * B := ih G
    have hmul : n * B ≤ n * max A B :=
      Nat.mul_le_mul_left n (Nat.le_max_right A B)
    have hmax : A ≤ max A B := Nat.le_max_left A B
    change A + solveWork n G ≤ 1 + (n+1) * max A B
    calc
      A + solveWork n G ≤ A + (1 + n * B) := Nat.add_le_add_left h A
      _ ≤ max A B + (1 + n * max A B) :=
        Nat.add_le_add hmax (Nat.add_le_add_left hmul 1)
      _ = 1 + (n+1) * max A B := by
        rw [Nat.succ_mul]
        ac_rfl

theorem total_work_le_peak (F : List (RClause Nat)) :
    totalSATWork F ≤ 2 + cnfMass F +
      formulaBound F * peakEliminationWork (formulaBound F) F := by
  have h := solve_work_le_peak (formulaBound F) F
  unfold totalSATWork
  omega

/-- The original implementation loops over numeric indices, even if absent.
    A single literal with a large binary-encoded index exposes this cost. -/
theorem singleton_index_work_lower (v : Nat) :
    v + 2 ≤ totalSATWork [[(v,true)]] := by
  have h := solve_work_ge_steps (formulaBound [[(v,true)]]) [[(v,true)]]
  have hb : formulaBound [[(v,true)]] = v+1 := by
    simp [formulaBound, clauseBound]
  rw [hb] at h
  unfold totalSATWork
  rw [hb]
  omega

theorem binary_index_work_lower (k : Nat) :
    2 ^ k + 2 ≤ totalSATWork [[(2^k,true)]] :=
  singleton_index_work_lower (2^k)

/-- Materialized residual CNF after all scheduled eliminations. -/
def finalResidual : Nat → List (RClause Nat) → List (RClause Nat)
  | 0, F => F
  | n+1, F => finalResidual n (eliminateCNF n F)

theorem final_residual_size_upper (n : Nat) (F : List (RClause Nat)) :
    (finalResidual n F).length ≤ F.length ^ (2^n) := by
  induction n generalizing F with
  | zero => simp [finalResidual]
  | succ n ih =>
    calc
      (finalResidual (n+1) F).length =
          (finalResidual n (eliminateCNF n F)).length := rfl
      _ ≤ (eliminateCNF n F).length ^ (2^n) := ih _
      _ ≤ (F.length * F.length) ^ (2^n) :=
        Nat.pow_le_pow_left (elimination_length_le_square n F) _
      _ = (F.length ^ 2) ^ (2^n) := by rw [pow_two]
      _ = F.length ^ (2^(n+1)) := by
        rw [← pow_mul, pow_succ]
        congr 1
        omega


/-! ## Analysis of the maximum elimination cost C_max.

The peak is controlled by the maximum materialized formula mass. A dense
input family also shows why no polynomial peak bound holds for this raw
list algorithm: it repeatedly materializes redundant resolvents. -/

theorem cnf_length_le_mass (F : List (RClause Nat)) :
    F.length ≤ cnfMass F := by
  induction F with
  | nil => simp [cnfMass]
  | cons c F ih =>
    simp only [cnfMass, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem drop_pivot_length_le (v : Nat) (c : RClause Nat) :
    (dropPivot v c).length ≤ c.length := by
  unfold dropPivot
  exact List.length_filter_le _ _

theorem restrict_mass_le (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    cnfMass (restrictCNF v b F) ≤ cnfMass F := by
  induction F with
  | nil => simp [restrictCNF, cnfMass]
  | cons c F ih =>
    have hd := drop_pivot_length_le v c
    by_cases h : (v,b) ∈ c
    · have he : restrictCNF v b (c::F) = restrictCNF v b F := by
        simp [restrictCNF, h]
      rw [he]
      change cnfMass (restrictCNF v b F) ≤ c.length + 1 + cnfMass F
      omega
    · have he : restrictCNF v b (c::F) = dropPivot v c :: restrictCNF v b F := by
        simp [restrictCNF, h]
      rw [he]
      change (dropPivot v c).length + 1 + cnfMass (restrictCNF v b F) ≤
        c.length + 1 + cnfMass F
      omega

def massCost (s : Nat) : Nat :=
  1 + 4*s + (s+1)*(s+1) + s*s

theorem mass_cost_mono {a b : Nat} (h : a ≤ b) : massCost a ≤ massCost b := by
  have h1 : 4*a ≤ 4*b := Nat.mul_le_mul_left 4 h
  have hs : a+1 ≤ b+1 := Nat.add_le_add_right h 1
  have h2 : (a+1)*(a+1) ≤ (b+1)*(b+1) := Nat.mul_le_mul hs hs
  have h3 : a*a ≤ b*b := Nat.mul_le_mul h h
  unfold massCost
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 1) h2) h3

theorem elimination_work_le_mass (v : Nat) (F : List (RClause Nat)) :
    eliminationWork v F ≤ massCost (cnfMass F) := by
  let P := restrictCNF v false F
  let N := restrictCNF v true F
  let S := cnfMass F
  have hp : P.length ≤ S := (restrict_length_le v false F).trans (cnf_length_le_mass F)
  have hn : N.length ≤ S := (restrict_length_le v true F).trans (cnf_length_le_mass F)
  have hm : cnfMass P ≤ S := restrict_mass_le v false F
  have h1 : (P.length+1)*(N.length+1) ≤ (S+1)*(S+1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hp) (Nat.succ_le_succ hn)
  have h2 : N.length * cnfMass P ≤ S*S := Nat.mul_le_mul hn hm
  change 1 + 4*S + (P.length+1)*(N.length+1) + N.length*cnfMass P ≤ massCost S
  unfold massCost
  omega

def peakMass : Nat → List (RClause Nat) → Nat
  | 0, F => cnfMass F
  | n+1, F => max (cnfMass F) (peakMass n (eliminateCNF n F))

theorem peak_work_le_mass (n : Nat) (F : List (RClause Nat)) :
    peakEliminationWork n F ≤ massCost (peakMass n F) := by
  induction n generalizing F with
  | zero => simp [peakEliminationWork]
  | succ n ih =>
    let G := eliminateCNF n F
    change max (eliminationWork n F) (peakEliminationWork n G) ≤
      massCost (max (cnfMass F) (peakMass n G))
    exact max_le
      ((elimination_work_le_mass n F).trans
        (mass_cost_mono (Nat.le_max_left _ _)))
      ((ih G).trans (mass_cost_mono (Nat.le_max_right _ _)))

theorem total_work_le_peak_mass (F : List (RClause Nat)) :
    totalSATWork F ≤ 2 + cnfMass F +
      formulaBound F * massCost (peakMass (formulaBound F) F) := by
  exact (total_work_le_peak F).trans
    (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (peak_work_le_mass _ F)) _)

/-- Raw list elimination squares the number of empty clauses.
No simplification of these already contradictory clauses is performed. -/
def allEmpty (F : List (RClause Nat)) : Prop := ∀ c ∈ F, c = []

theorem restrict_all_empty (v : Nat) (b : Bool) (F : List (RClause Nat))
    (h : allEmpty F) : restrictCNF v b F = F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hc : c = [] := h c (by simp)
    have ht : allEmpty F := by
      intro d hd
      exact h d (by simp [hd])
    subst c
    simpa [restrictCNF, dropPivot] using
      congrArg (List.cons ([] : RClause Nat)) (ih ht)

theorem eliminate_empty_length (v : Nat) (F : List (RClause Nat))
    (h : allEmpty F) : (eliminateCNF v F).length = F.length * F.length := by
  rw [eliminate_cnf_size, restrict_all_empty v false F h, restrict_all_empty v true F h]

theorem eliminate_all_empty (v : Nat) (F : List (RClause Nat))
    (h : allEmpty F) : allEmpty (eliminateCNF v F) := by
  intro c hc
  have hc' : c ∈ F.flatMap (fun p => F.map (fun q => p ++ q)) := by
    simpa [eliminateCNF, resolveBlocks, restrict_all_empty v false F h,
      restrict_all_empty v true F h] using hc
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  rw [h p hp, h q hq]
  rfl

theorem empty_residual_exact (n : Nat) (F : List (RClause Nat))
    (h : allEmpty F) : (finalResidual n F).length = F.length ^ (2^n) := by
  induction n generalizing F with
  | zero => simp [finalResidual]
  | succ n ih =>
    calc
      (finalResidual (n+1) F).length =
          (finalResidual n (eliminateCNF n F)).length := rfl
      _ = (eliminateCNF n F).length ^ (2^n) := ih _ (eliminate_all_empty n F h)
      _ = (F.length ^ 2) ^ (2^n) := by rw [eliminate_empty_length n F h, pow_two]
      _ = F.length ^ (2^(n+1)) := by
        rw [← pow_mul, pow_succ]
        congr 1
        omega

theorem residual_le_peak (n : Nat) (F : List (RClause Nat)) :
    (finalResidual (n+1) F).length ≤ peakEliminationWork (n+1) F := by
  induction n generalizing F with
  | zero =>
    change (eliminateCNF 0 F).length ≤
      max (eliminationWork 0 F) (peakEliminationWork 0 (eliminateCNF 0 F))
    exact (elimination_work_ge_output 0 F).trans (Nat.le_max_left _ _)
  | succ n ih =>
    change (finalResidual (n+1) (eliminateCNF (n+1) F)).length ≤
      max (eliminationWork (n+1) F) (peakEliminationWork (n+1) (eliminateCNF (n+1) F))
    exact (ih _).trans (Nat.le_max_right _ _)

/-- All variable indices 0 through n occur, so this is not the sparse-index issue. -/
def densePeakInput (n : Nat) : List (RClause Nat) :=
  ([(n,true),(n,false)] ++ (List.range n).map (fun i => (i,true))) :: [[],[]]

theorem dense_peak_initial (n : Nat) (b : Bool) :
    restrictCNF n b (densePeakInput n) = [[],[]] := by
  cases b <;> simp [densePeakInput, restrictCNF, dropPivot]

theorem dense_peak_first (n : Nat) :
    eliminateCNF n (densePeakInput n) = [[],[],[],[]] := by
  rw [eliminateCNF, dense_peak_initial, dense_peak_initial]
  rfl

theorem clause_bound_upper (c : RClause Nat) (n : Nat)
    (h : ∀ l ∈ c, l.1 < n) : clauseBound c ≤ n := by
  induction c with
  | nil => simp [clauseBound]
  | cons l c ih =>
    have hl := h l (by simp)
    have ht : ∀ x ∈ c, x.1 < n := by
      intro x hx
      exact h x (by simp [hx])
    change max (l.1+1) (clauseBound c) ≤ n
    exact max_le (by omega) (ih ht)

theorem dense_peak_bound (n : Nat) : formulaBound (densePeakInput n) = n+1 := by
  let C : RClause Nat := (List.range n).map (fun i => (i,true))
  have hc : clauseBound C ≤ n := by
    apply clause_bound_upper
    intro l hl
    change l ∈ (List.range n).map (fun i => (i,true)) at hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mp hi
  have hh : clauseBound C ≤ n+1 := hc.trans (Nat.le_succ n)
  change max (max (n+1) (max (n+1) (clauseBound C))) (max 0 (max 0 0)) = n+1
  simp [max_eq_left hh]

theorem dense_peak_mass (n : Nat) : cnfMass (densePeakInput n) = n+5 := by
  simp [densePeakInput, cnfMass]

/-- Explicit double-exponential peak lower bound for a linear-mass family.
It is a lower bound for THIS implementation, not for SAT in general. -/
theorem dense_peak_lower (n : Nat) :
    4 ^ (2^(n+1)) ≤ peakEliminationWork (formulaBound (densePeakInput (n+1)))
      (densePeakInput (n+1)) := by
  rw [dense_peak_bound]
  change 4 ^ (2^(n+1)) ≤ max (eliminationWork (n+1) (densePeakInput (n+1)))
    (peakEliminationWork (n+1) (eliminateCNF (n+1) (densePeakInput (n+1))))
  rw [dense_peak_first]
  have h : allEmpty ([[],[],[],[]] : List (RClause Nat)) := by simp [allEmpty]
  have he := empty_residual_exact (n+1) _ h
  have hp := residual_le_peak n ([[],[],[],[]] : List (RClause Nat))
  have hl : ([[],[],[],[]] : List (RClause Nat)).length = 4 := rfl
  rw [hl] at he
  rw [he] at hp
  exact hp.trans (Nat.le_max_right _ _)


/-! Final general-SAT certificate for the reduced solver.
The accounting charge below is an explicit size-based model for list
processing, including intermediate raw resolvents before deduplication.
It is NOT a proven TM2 runtime or a polynomial bound on all SAT inputs. -/

abbrev dpVariables (F : List (RClause Nat)) : List Nat :=
  (F.flatMap fun c => c.map Prod.fst).eraseDups

def dpPeak : List Nat → List (RClause Nat) → Nat
  | [], F => cnfMass F
  | v::vs, F =>
    if [] ∈ F then cnfMass F
    else max (cnfMass F + cnfMass (dpRaw v F))
      (dpPeak vs (dpEliminate v F))

def dpWork : List Nat → List (RClause Nat) → Nat
  | [], _ => 1
  | v::vs, F =>
    if [] ∈ F then massCost (cnfMass F)
    else massCost (cnfMass F + cnfMass (dpRaw v F)) +
      dpWork vs (dpEliminate v F)

def dpTotalWork (F : List (RClause Nat)) : Nat :=
  massCost (cnfMass F) + dpWork (dpVariables F) F

theorem dp_work_le_peak (vs : List Nat) (F : List (RClause Nat)) :
    dpWork vs F ≤ 1 + vs.length * massCost (dpPeak vs F) := by
  induction vs generalizing F with
  | nil => simp [dpWork]
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · simp only [dpWork, dpPeak, if_pos he, List.length_cons, Nat.succ_mul]
      omega
    · simp only [dpWork, dpPeak, if_neg he, List.length_cons]
      let s := cnfMass F + cnfMass (dpRaw v F)
      let G := dpEliminate v F
      let t := dpPeak vs G
      change massCost s + dpWork vs G ≤
        1 + (vs.length+1) * massCost (max s t)
      have hrec : dpWork vs G ≤ 1 + vs.length * massCost t := ih G
      have hleft : massCost s ≤ massCost (max s t) :=
        mass_cost_mono (Nat.le_max_left s t)
      have hright : vs.length * massCost t ≤
          vs.length * massCost (max s t) :=
        Nat.mul_le_mul_left _ (mass_cost_mono (Nat.le_max_right s t))
      calc
        massCost s + dpWork vs G ≤
          massCost s + (1 + vs.length * massCost t) :=
            Nat.add_le_add_left hrec _
        _ ≤ massCost (max s t) + (1 + vs.length * massCost (max s t)) :=
          Nat.add_le_add hleft (Nat.add_le_add_left hright 1)
        _ = 1 + (vs.length+1) * massCost (max s t) := by
          rw [Nat.succ_mul]
          ac_rfl

theorem dp_variables_length_le (F : List (RClause Nat)) :
    (dpVariables F).length ≤ cnfMass F := by
  have hflat : (F.flatMap fun c => c.map Prod.fst).length ≤ cnfMass F := by
    induction F with
    | nil => simp [cnfMass]
    | cons c F ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
        cnfMass, List.map_cons, List.sum_cons] at *
      omega
  have dedupBound (n : Nat) (xs : List Nat) (h : xs.length ≤ n) :
      xs.eraseDups.length ≤ xs.length := by
    induction n generalizing xs with
    | zero =>
      cases xs with
      | nil => simp
      | cons a xs => simp at h
    | succ n ih =>
      cases xs with
      | nil => simp
      | cons a xs =>
        have hx : xs.length ≤ n := Nat.le_of_succ_le_succ h
        have hf : (xs.filter fun b => !b == a).length ≤ xs.length :=
          List.length_filter_le _ _
        have hr := ih (xs.filter fun b => !b == a) (hf.trans hx)
        simp only [List.eraseDups_cons, List.length_cons]
        exact Nat.succ_le_succ (hr.trans hf)
  have hd : (dpVariables F).length ≤
      (F.flatMap fun c => c.map Prod.fst).length :=
    dedupBound _ _ (Nat.le_refl _)
  exact hd.trans hflat

/-- One end-to-end statement: exact SAT, exact UNSAT, agreement with the
previous general solver, and total size-accounting upper bound.
The peak contains raw resolvents as well as retained clauses. -/
theorem general_sat_final (F : List (RClause Nat)) :
    (generalSATReduced F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (generalSATReduced F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    generalSATReduced F = generalSAT F ∧
    dpTotalWork F ≤ massCost (cnfMass F) + 1 +
      cnfMass F * massCost (dpPeak (dpVariables F) F) := by
  refine ⟨general_sat_reduced_correct F, ?_,
    general_sat_reduced_agrees F, ?_⟩
  · rw [general_sat_reduced_agrees]
    exact general_unsat_correct F
  · have h := dp_work_le_peak (dpVariables F) F
    have hk := Nat.mul_le_mul_right (massCost (dpPeak (dpVariables F) F))
      (dp_variables_length_le F)
    unfold dpTotalWork
    omega


/-! Stage 1: avoid cross-product materialization by traversing restricted
CNFs depth-first. This alternative trades the resolvent-size bottleneck
for the number of explored branches. Polynomial space does not imply
polynomial time. The following charges count list mass, not TM2 steps. -/

def branchSAT : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F =>
    if [] ∈ F then false else
      if F.isEmpty then true else
        branchSAT vs (restrictCNF v false F) ||
        branchSAT vs (restrictCNF v true F)

theorem branch_sat_correct (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ vs) :
    branchSAT vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil =>
    simpa [branchSAT, dpSolve] using dp_solve_correct [] F h
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [branchSAT, he, hn]
    · cases F with
      | nil => simp [branchSAT, cnfHolds]
      | cons c cs =>
        let G := c::cs
        have cover (b : Bool) :
            ∀ d ∈ restrictCNF v b G, ∀ l ∈ d, l.1 ∈ vs := by
          intro d hd l hl
          obtain ⟨e,he',rfl⟩ := List.mem_map.mp hd
          have hl' : l ∈ e ∧ l.1 ≠ v := by simpa [dropPivot] using hl
          rcases List.mem_cons.mp
              (h e (List.mem_filter.mp he').1 l hl'.1) with hv | hv
          · exact False.elim (hl'.2 hv)
          · exact hv
        have h0 := ih _ (cover false)
        have h1 := ih _ (cover true)
        change branchSAT (v::vs) G = true ↔ ∃ a : Nat → Bool, cnfHolds a G
        have hne : G.isEmpty = false := rfl
        have heG : [] ∉ G := he
        have hs : branchSAT (v::vs) G =
            (branchSAT vs (restrictCNF v false G) ||
             branchSAT vs (restrictCNF v true G)) := by
          rw [branchSAT, if_neg heG]
          simp only [hne, Bool.false_eq_true, if_false]
        rw [hs, Bool.or_eq_true, h0, h1]
        constructor
        · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
          · exact ⟨Function.update a v false,
              (restrict_cnf_correct a v false G).mp ha⟩
          · exact ⟨Function.update a v true,
              (restrict_cnf_correct a v true G).mp ha⟩
        · rintro ⟨a,ha⟩
          have hu : cnfHolds (Function.update a v (a v)) G := by simpa using ha
          cases hb : a v
          · left
            exact ⟨a, (restrict_cnf_correct a v false G).mpr (by simpa [hb] using hu)⟩
          · right
            exact ⟨a, (restrict_cnf_correct a v true G).mpr (by simpa [hb] using hu)⟩

def branchGeneralSAT (F : List (RClause Nat)) : Bool :=
  branchSAT (dpVariables F) F

theorem branch_general_correct (F : List (RClause Nat)) :
    branchGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  apply branch_sat_correct
  intro c hc l hl
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

/-- Total residual mass along the largest root-to-leaf path of the full
restriction tree (an upper envelope even when branches are pruned). -/
def branchStackMass : List Nat → List (RClause Nat) → Nat
  | [], F => cnfMass F
  | v::vs, F => cnfMass F + max
      (branchStackMass vs (restrictCNF v false F))
      (branchStackMass vs (restrictCNF v true F))

theorem branch_stack_bound (vs : List Nat) (F : List (RClause Nat)) :
    branchStackMass vs F ≤ (vs.length+1)*cnfMass F := by
  induction vs generalizing F with
  | nil => simp [branchStackMass]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left (vs.length+1) (restrict_mass_le v false F))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left (vs.length+1) (restrict_mass_le v true F))
    calc
      branchStackMass (v::vs) F ≤ cnfMass F + (vs.length+1)*cnfMass F :=
        Nat.add_le_add_left (max_le h0 h1) _
      _ = ((v::vs).length+1)*cnfMass F := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- Full-tree size charge. This includes both branches even when evaluation
short-circuits; it is a conservative envelope, not actual machine time. -/
def branchTreeCharge : List Nat → List (RClause Nat) → Nat
  | [], F => massCost (cnfMass F)
  | v::vs, F => massCost (cnfMass F) +
      branchTreeCharge vs (restrictCNF v false F) +
      branchTreeCharge vs (restrictCNF v true F)

theorem branch_tree_charge_bound (vs : List Nat) (F : List (RClause Nat)) :
    branchTreeCharge vs F ≤ treeNodes vs.length * massCost (cnfMass F) := by
  induction vs generalizing F with
  | nil => simp [branchTreeCharge, treeNodes]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left (treeNodes vs.length)
        (mass_cost_mono (restrict_mass_le v false F)))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left (treeNodes vs.length)
        (mass_cost_mono (restrict_mass_le v true F)))
    calc
      branchTreeCharge (v::vs) F ≤ massCost (cnfMass F) +
          treeNodes vs.length * massCost (cnfMass F) +
          treeNodes vs.length * massCost (cnfMass F) :=
        Nat.add_le_add (Nat.add_le_add_left h0 _) h1
      _ = treeNodes (v::vs).length * massCost (cnfMass F) := by
        simp only [List.length_cons, treeNodes]
        ring

/-- Stage 1 final: retain the existing general-SAT semantics and replace the
materialized resolvent blow-up with a polynomial path-mass bound. The total
full-tree charge still has an exponential upper bound. -/
theorem branch_general_final (F : List (RClause Nat)) :
    (branchGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    branchGeneralSAT F = generalSATReduced F ∧
    branchStackMass (dpVariables F) F ≤ (cnfMass F+1)*cnfMass F ∧
    branchTreeCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) := by
  refine ⟨branch_general_correct F, ?_, ?_, branch_tree_charge_bound _ _⟩
  · have h := (branch_general_correct F).trans (general_sat_reduced_correct F).symm
    cases hb : branchGeneralSAT F <;> cases hd : generalSATReduced F <;> simp_all
  · exact (branch_stack_bound _ _).trans
      (Nat.mul_le_mul_right (cnfMass F) (Nat.add_le_add_right (dp_variables_length_le F) 1))


/-! Stage 2: count visited nodes of the actual short-circuit recursion,
not the number of stored clauses. The charge is still a list-size model. -/

def branchVisits : List Nat → List (RClause Nat) → Nat
  | [], _ => 1
  | v::vs, F =>
    if [] ∈ F then 1 else if F.isEmpty then 1 else
      1 + branchVisits vs (restrictCNF v false F) +
        (if branchSAT vs (restrictCNF v false F) then 0
         else branchVisits vs (restrictCNF v true F))

def branchCharge : List Nat → List (RClause Nat) → Nat
  | [], F => massCost (cnfMass F)
  | v::vs, F =>
    if [] ∈ F then massCost (cnfMass F) else
      if F.isEmpty then massCost (cnfMass F) else
        massCost (cnfMass F) + branchCharge vs (restrictCNF v false F) +
          (if branchSAT vs (restrictCNF v false F) then 0
           else branchCharge vs (restrictCNF v true F))

theorem branch_charge_le_visits (vs : List Nat) (F : List (RClause Nat)) :
    branchCharge vs F ≤ branchVisits vs F * massCost (cnfMass F) := by
  induction vs generalizing F with
  | nil => simp [branchCharge, branchVisits]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v false F)))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v true F)))
    by_cases he : [] ∈ F
    · simp [branchCharge, branchVisits, he]
    · by_cases hz : F.isEmpty = true
      · simp [branchCharge, branchVisits, he, hz]
      · by_cases hb : branchSAT vs (restrictCNF v false F) = true
        · simp only [branchCharge, branchVisits, if_neg he, if_neg hz,
            if_pos hb, Nat.add_zero, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left h0 _
        · simp only [branchCharge, branchVisits, if_neg he, if_neg hz,
            if_neg hb, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add (Nat.add_le_add_left h0 _) h1

theorem branch_visits_bound (vs : List Nat) (F : List (RClause Nat)) :
    branchVisits vs F ≤ treeNodes vs.length := by
  induction vs generalizing F with
  | nil => simp [branchVisits, treeNodes]
  | cons v vs ih =>
    have h0 := ih (restrictCNF v false F)
    have h1 := ih (restrictCNF v true F)
    by_cases he : [] ∈ F
    · simp only [branchVisits, if_pos he, List.length_cons, treeNodes]
      omega
    · by_cases hz : F.isEmpty = true
      · simp only [branchVisits, if_neg he, if_pos hz, List.length_cons, treeNodes]
        omega
      · by_cases hb : branchSAT vs (restrictCNF v false F) = true
        · simp only [branchVisits, if_neg he, if_neg hz, if_pos hb,
            List.length_cons, treeNodes, Nat.add_zero]
          omega
        · simp only [branchVisits, if_neg he, if_neg hz, if_neg hb,
            List.length_cons, treeNodes]
          omega

/-- Explicit exponential family for the current depth-first solver:
n tautological clauses, then two contradictory unit clauses on variable 0.
The tautologies are not removed by branchSAT before it visits their variables. -/
def branchHard : Nat → List (RClause Nat)
  | 0 => [[(0,true)],[(0,false)]]
  | n+1 => [(n+1,true),(n+1,false)] :: branchHard n

def hardOrder : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: hardOrder n

theorem branch_hard_bound (n : Nat) : boundedCNF (n+1) (branchHard n) := by
  induction n with
  | zero =>
    intro c hc l hl
    simp [branchHard] at hc
    rcases hc with rfl | rfl <;> simp at hl <;> subst l <;> decide
  | succ n ih =>
    intro c hc l hl
    rcases List.mem_cons.mp hc with rfl | hc
    · simp at hl
      rcases hl with rfl | rfl <;> omega
    · have h := ih c hc l hl
      omega

theorem branch_hard_nonempty (n : Nat) :
    (branchHard n).isEmpty = false ∧ [] ∉ branchHard n := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · rfl
    · simpa [branchHard] using ih.2

theorem restrict_absent_identity (v : Nat) (b : Bool) (F : List (RClause Nat))
    (h : boundedCNF v F) : restrictCNF v b F = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have hne : ∀ l ∈ c, l.1 ≠ v := by
      intro l hl he
      have hh := h c (by simp) l hl
      omega
    have hm : (v,b) ∉ c := by
      intro hm
      exact hne (v,b) hm rfl
    have hc : dropPivot v c = c := by
      unfold dropPivot
      apply List.filter_eq_self.mpr
      intro l hl
      simp [hne l hl]
    have ht : boundedCNF v cs := by
      intro d hd l hl
      exact h d (by simp [hd]) l hl
    have he : restrictCNF v b (c::cs) = dropPivot v c :: restrictCNF v b cs := by
      simp [restrictCNF, hm]
    rw [he, hc, ih ht]

theorem branch_hard_step (n : Nat) (b : Bool) :
    restrictCNF (n+1) b (branchHard (n+1)) = branchHard n := by
  have hm : (n+1,b) ∈ ([(n+1,true),(n+1,false)] : RClause Nat) := by
    cases b <;> simp
  have he : restrictCNF (n+1) b (branchHard (n+1)) =
      restrictCNF (n+1) b (branchHard n) := by
    simp [branchHard, restrictCNF, hm]
  rw [he, restrict_absent_identity _ _ _ (branch_hard_bound n)]

theorem branch_hard_rejects (n : Nat) :
    branchSAT (hardOrder n) (branchHard n) = false := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [hardOrder, branchSAT, if_neg (branch_hard_nonempty (n+1)).2]
    simp only [(branch_hard_nonempty (n+1)).1, Bool.false_eq_true, if_false,
      branch_hard_step, ih, Bool.false_or]

theorem branch_hard_visits (n : Nat) :
    branchVisits (hardOrder n) (branchHard n) = 2^(n+2)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [hardOrder, branchVisits, if_neg (branch_hard_nonempty (n+1)).2]
    simp only [(branch_hard_nonempty (n+1)).1, Bool.false_eq_true, if_false,
      branch_hard_step, branch_hard_rejects, Nat.add_zero, ih]
    have hp : 0 < 2^(n+2) := by positivity
    have hp' : (2 : Nat)^(n+1+2) = 2^(n+2)*2 := by
      rw [show n+1+2 = (n+2)+1 by omega, pow_succ]
    rw [hp']
    omega

theorem branch_hard_mass (n : Nat) : cnfMass (branchHard n) = 3*n+4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 3 + cnfMass (branchHard n) = 3*(n+1)+4
    omega

/-- Conditional cost-model connection; a polynomial visit bound would suffice.
No such bound is assumed to hold on all CNFs. -/
theorem branch_total_conditional (F : List (RClause Nat)) (B : Nat)
    (h : branchVisits (dpVariables F) F ≤ B) :
    branchCharge (dpVariables F) F ≤ B * massCost (cnfMass F) :=
  (branch_charge_le_visits _ _).trans (Nat.mul_le_mul_right _ h)


/-! Restore the identical-residual reuse rule of the previous BUSY papers.
In the decision semiring, OR of two identical residual decisions is that
decision itself. This optimization does not assume a polynomial number of
distinct residuals. For counting, the two equal contributions must instead
be added (or multiplied by two). -/

def paperReuseSAT : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F =>
    if [] ∈ F then false else if F.isEmpty then true else
      let A := restrictCNF v false F
      let B := restrictCNF v true F
      if A = B then paperReuseSAT vs A
      else paperReuseSAT vs A || paperReuseSAT vs B

theorem paper_reuse_eq (vs : List Nat) (F : List (RClause Nat)) :
    paperReuseSAT vs F = branchSAT vs F := by
  induction vs generalizing F with
  | nil => rfl
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · simp [paperReuseSAT, branchSAT, he]
    · by_cases hz : F.isEmpty = true
      · simp [paperReuseSAT, branchSAT, he, hz]
      · by_cases hab : restrictCNF v false F = restrictCNF v true F
        · simp [paperReuseSAT, branchSAT, he, hz, hab, ih]
        · simp [paperReuseSAT, branchSAT, he, hz, hab, ih]

def paperReuseGeneralSAT (F : List (RClause Nat)) : Bool :=
  paperReuseSAT (dpVariables F) F

theorem paper_reuse_general_correct (F : List (RClause Nat)) :
    paperReuseGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  unfold paperReuseGeneralSAT
  rw [paper_reuse_eq]
  exact branch_general_correct F

def paperReuseVisits : List Nat → List (RClause Nat) → Nat
  | [], _ => 1
  | v::vs, F =>
    if [] ∈ F then 1 else if F.isEmpty then 1 else
      let A := restrictCNF v false F
      let B := restrictCNF v true F
      if A = B then 1 + paperReuseVisits vs A
      else 1 + paperReuseVisits vs A +
        (if paperReuseSAT vs A then 0 else paperReuseVisits vs B)

theorem paper_reuse_hard_visits (n : Nat) :
    paperReuseVisits (hardOrder n) (branchHard n) = n+2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [hardOrder, paperReuseVisits, if_neg (branch_hard_nonempty (n+1)).2]
    simp only [(branch_hard_nonempty (n+1)).1, Bool.false_eq_true,
      if_false, branch_hard_step, ih]
    simp only [if_true]
    omega

/-- The original obstruction family is handled exactly by the old
reuse rule, while both general correctness and the independent-component
and weighted-elimination identities remain available. -/
theorem paper_reuse_family_final (n : Nat) :
    cnfMass (branchHard n) = 3*n+4 ∧
    branchVisits (hardOrder n) (branchHard n) = 2^(n+2)-1 ∧
    paperReuseVisits (hardOrder n) (branchHard n) = n+2 ∧
    paperReuseSAT (hardOrder n) (branchHard n) = false := by
  refine ⟨branch_hard_mass n, branch_hard_visits n,
    paper_reuse_hard_visits n, ?_⟩
  rw [paper_reuse_eq, branch_hard_rejects]


/-! End-to-end accounting for the executable identical-residual solver.
Each visit charges for the restrictions, equality check and local list
processing. This is an explicit size-charge model, not a TM2 certificate. -/

def paperReuseCharge : List Nat → List (RClause Nat) → Nat
  | [], F => massCost (cnfMass F)
  | v::vs, F =>
    if [] ∈ F then massCost (cnfMass F) else
      if F.isEmpty then massCost (cnfMass F) else
        let A := restrictCNF v false F
        let B := restrictCNF v true F
        if A = B then massCost (cnfMass F) + paperReuseCharge vs A
        else massCost (cnfMass F) + paperReuseCharge vs A +
          (if paperReuseSAT vs A then 0 else paperReuseCharge vs B)

theorem paper_reuse_charge_bound (vs : List Nat) (F : List (RClause Nat)) :
    paperReuseCharge vs F ≤ paperReuseVisits vs F * massCost (cnfMass F) := by
  induction vs generalizing F with
  | nil => simp [paperReuseCharge, paperReuseVisits]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v false F)))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v true F)))
    by_cases he : [] ∈ F
    · simp [paperReuseCharge, paperReuseVisits, he]
    · by_cases hz : F.isEmpty = true
      · simp [paperReuseCharge, paperReuseVisits, he, hz]
      · by_cases hab : restrictCNF v false F = restrictCNF v true F
        · simp only [paperReuseCharge, paperReuseVisits, if_neg he,
            if_neg hz, if_pos hab, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left h0 _
        · by_cases hb : paperReuseSAT vs (restrictCNF v false F) = true
          · simp only [paperReuseCharge, paperReuseVisits, if_neg he,
              if_neg hz, if_neg hab, if_pos hb, Nat.add_zero, Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add_left h0 _
          · simp only [paperReuseCharge, paperReuseVisits, if_neg he,
              if_neg hz, if_neg hab, if_neg hb, Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add (Nat.add_le_add_left h0 _) h1

theorem paper_reuse_visits_le_branch (vs : List Nat) (F : List (RClause Nat)) :
    paperReuseVisits vs F ≤ branchVisits vs F := by
  induction vs generalizing F with
  | nil => simp [paperReuseVisits, branchVisits]
  | cons v vs ih =>
    have h0 := ih (restrictCNF v false F)
    have h1 := ih (restrictCNF v true F)
    by_cases he : [] ∈ F
    · simp [paperReuseVisits, branchVisits, he]
    · by_cases hz : F.isEmpty = true
      · simp [paperReuseVisits, branchVisits, he, hz]
      · by_cases hab : restrictCNF v false F = restrictCNF v true F
        · simp only [paperReuseVisits, branchVisits, if_neg he,
            if_neg hz, if_pos hab]
          omega
        · by_cases hb : branchSAT vs (restrictCNF v false F) = true
          · simp only [paperReuseVisits, branchVisits, if_neg he,
              if_neg hz, if_neg hab, paper_reuse_eq, if_pos hb, Nat.add_zero]
            omega
          · simp only [paperReuseVisits, branchVisits, if_neg he,
              if_neg hz, if_neg hab, paper_reuse_eq, if_neg hb]
            omega

theorem paper_reuse_hard_charge (n : Nat) :
    paperReuseCharge (hardOrder n) (branchHard n) ≤
      (n+2)*massCost (3*n+4) := by
  have h := paper_reuse_charge_bound (hardOrder n) (branchHard n)
  rw [paper_reuse_hard_visits, branch_hard_mass] at h
  exact h

/-- Final unconditional certificate for all finite CNFs: exact decision,
agreement, nonincreasing visits and the complete explicit size-charge
upper bound. This is not an assertion that every input takes polynomial time. -/
theorem paper_general_final (F : List (RClause Nat)) :
    (paperReuseGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (paperReuseGeneralSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    paperReuseGeneralSAT F = generalSATReduced F ∧
    paperReuseVisits (dpVariables F) F ≤ branchVisits (dpVariables F) F ∧
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) := by
  have hcorrect := paper_reuse_general_correct F
  have hagree : paperReuseGeneralSAT F = generalSATReduced F := by
    have h := hcorrect.trans (general_sat_reduced_correct F).symm
    cases hp : paperReuseGeneralSAT F <;> cases hd : generalSATReduced F <;> simp_all
  refine ⟨hcorrect, ?_, hagree, paper_reuse_visits_le_branch _ _, ?_⟩
  · rw [hagree]
    exact (general_sat_final F).2.1
  · exact (paper_reuse_charge_bound _ _).trans
      (Nat.mul_le_mul_right _
        ((paper_reuse_visits_le_branch _ _).trans (branch_visits_bound _ _)))


/-! Connect the prior paper's bounded representation theorem to the
original witness-count specification and to the general CNF decision.
The representation hypothesis is pointwise, not merely agreement of answers.
The cell count is separate from the cost of constructing the representation. -/

theorem prior_table_exact_transport {k : Nat}
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool)
    (s : Fin k) (n : Nat) (R : List Bool → Bool)
    (h : ∀ w, w.length ≤ n → accepts step out s w = R w) :
    (table step out n)[s.val] = count n R ∧
    (0 < (table step out n)[s.val] ↔
      ∃ w : List Bool, w.length ≤ n ∧ R w = true) ∧
    cells k n = k * (n+1) := by
  have hc : (table step out n)[s.val] = count n R :=
    (table_correct step out n s).trans
      (bounded_count_congr n (accepts step out s) R h)
  refine ⟨hc, ?_, cells_exact k n⟩
  rw [hc, count_pos]

theorem prior_table_polynomial_cells (k n C d : Nat)
    (h : k ≤ C * (n+1)^d) :
    cells k n ≤ C * (n+1)^(d+1) := by
  rw [cells_exact, pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right (n+1) h

/-- Uniform bridge from the actual representation-based decider.
No polynomial-time fact is inferred from the cell count alone. -/
theorem prior_table_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (k : List Bool → Nat)
    (step : (x : List Bool) → Fin (k x) → Bool → Fin (k x))
    (out : (x : List Bool) → Fin (k x) → Bool)
    (s : (x : List Bool) → Fin (k x))
    (hrep : ∀ x w, w.length ≤ p.eval x.length →
      accepts (step x) (out x) (s x) w = R (x,w))
    (htime : IsPolyTime (fun x : List Bool =>
      decide (0 < (table (step x) (out x) (p.eval x.length))[(s x).val]))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ htime
  intro x
  rw [decide_eq_true_eq]
  exact (prior_table_exact_transport (step x) (out x) (s x)
    (p.eval x.length) (fun w => R (x,w)) (hrep x)).2.1

/-- Reuse all verified CNF paths and their explicit accounting bounds. -/
theorem prior_cnf_all_paths (F : List (RClause Nat)) :
    (paperReuseGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (paperReuseGeneralSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    paperReuseGeneralSAT F = generalSAT F ∧
    branchStackMass (dpVariables F) F ≤ (cnfMass F+1)*cnfMass F ∧
    paperReuseCharge (dpVariables F) F ≤
      paperReuseVisits (dpVariables F) F * massCost (cnfMass F) ∧
    dpTotalWork F ≤ massCost (cnfMass F) + 1 +
      cnfMass F * massCost (dpPeak (dpVariables F) F) := by
  have hp := paper_general_final F
  have hd := general_sat_final F
  have hb := branch_general_final F
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hd.2.2.1,
    hb.2.2.1, paper_reuse_charge_bound _ _, hd.2.2.2⟩


/-! Concrete preprocessing machine for the known inclusion P ⊆ NP.
It removes the first component's outer delimiter and discards the second
component. It does not assume general polynomial-time machine composition. -/

private abbrev prefixMachine : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m l :=
    if l = 0 then
      .pop false (fun _ b => b) (.branch (fun s => s == some true)
        (.pop false (fun _ b => b)
          (.push true (fun s => s.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0)))))
        (.load (fun _ => none) (.goto (fun _ => 1))))
    else if l = 1 then
      .pop false (fun _ b => b) (.branch Option.isSome
        (.load (fun _ => none) (.goto (fun _ => 1)))
        (.load (fun _ => none) (.goto (fun _ => 2))))
    else
      .pop true (fun _ b => b) (.branch Option.isSome
        (.push false (fun s => s.getD false)
          (.load (fun _ => none) (.goto (fun _ => 2))))
        (.load (fun _ => none) .halt))

private abbrev prefixCfg (l : Option (Fin 3)) (inp tmp : List Bool) :
    prefixMachine.Cfg :=
  ⟨l, none, fun k => if (show Bool from k) = true then tmp else inp⟩

/-- A concrete certificate for the preprocessing map, including the running time.
The polynomial is the encoded input length plus two. -/
noncomputable def prefixProjectionCertificate :
    Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
      (BitstringEncoding.bitEncode : List Bool → List Bool) Prod.fst := by
  let step := prefixMachine.step
  have one (a b : prefixMachine.Cfg) (h : step a = some b) :
      StateTransition.EvalsToInTime step a (some b) 1 :=
    ⟨⟨1, by exact h⟩, le_rfl⟩
  have readStep (b : Bool) (rest tmp : List Bool) :
      step (prefixCfg (some 0) (true::b::rest) tmp) =
        some (prefixCfg (some 0) rest (b::tmp)) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have readEnd (rest tmp : List Bool) :
      step (prefixCfg (some 0) (false::rest) tmp) =
        some (prefixCfg (some 1) rest tmp) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have discardStep (b : Bool) (rest tmp : List Bool) :
      step (prefixCfg (some 1) (b::rest) tmp) =
        some (prefixCfg (some 1) rest tmp) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have discardEnd (tmp : List Bool) :
      step (prefixCfg (some 1) [] tmp) =
        some (prefixCfg (some 2) [] tmp) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have restoreStep (b : Bool) (rest inp : List Bool) :
      step (prefixCfg (some 2) inp (b::rest)) =
        some (prefixCfg (some 2) (b::inp) rest) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have restoreEnd (inp : List Bool) :
      step (prefixCfg (some 2) inp []) =
        some (prefixCfg none inp []) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have reading (xs rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixCfg (some 0) (BitstringEncoding.delimit xs ++ rest) tmp)
        (some (prefixCfg (some 1) rest (xs.reverse ++ tmp))) (xs.length+1) := by
    induction xs generalizing tmp with
    | nil =>
      simpa [BitstringEncoding.delimit] using one _ _ (readEnd rest tmp)
    | cons b xs ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (readStep b (BitstringEncoding.delimit xs ++ rest) tmp))
        (ih (b::tmp))
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc,
        Nat.add_assoc] using h
  have discarding (rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixCfg (some 1) rest tmp) (some (prefixCfg (some 2) [] tmp))
        (rest.length+1) := by
    induction rest with
    | nil => exact one _ _ (discardEnd tmp)
    | cons b rest ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (discardStep b rest tmp)) ih
      simpa [Nat.add_assoc] using h
  have restoring (tmp inp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixCfg (some 2) inp tmp) (some (prefixCfg none (tmp.reverse ++ inp) []))
        (tmp.length+1) := by
    induction tmp generalizing inp with
    | nil => simpa using one _ _ (restoreEnd inp)
    | cons b tmp ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (restoreStep b tmp inp)) (ih (b::inp))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h
  have initial (xs : List Bool) :
      Turing.initList prefixMachine xs = prefixCfg (some 0) xs [] := by
    unfold Turing.initList prefixCfg
    congr 1 <;> (funext k; change Bool at k; cases k <;> rfl)
  have final (xs : List Bool) :
      Turing.haltList prefixMachine xs = prefixCfg none xs [] := by
    unfold Turing.haltList prefixCfg
    congr 1 <;> (funext k; change Bool at k; cases k <;> rfl)
  refine {
    tm := prefixMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := ?_ }
  intro a
  let xs := BitstringEncoding.bitEncode a.1
  let rest := BitstringEncoding.bitEncode a.2
  change StateTransition.EvalsToInTime step
    (Turing.initList prefixMachine (List.map id (BitstringEncoding.delimit xs ++ rest)))
    (some (Turing.haltList prefixMachine (List.map id xs)))
    ((Polynomial.X + 2 : Polynomial Nat).eval (BitstringEncoding.delimit xs ++ rest).length)
  rw [List.map_id, List.map_id, initial, final]
  have hr : StateTransition.EvalsToInTime step
      (prefixCfg (some 0) (BitstringEncoding.delimit xs ++ rest) [])
      (some (prefixCfg (some 1) rest xs.reverse)) (xs.length+1) := by
    simpa using reading xs rest []
  have hf : StateTransition.EvalsToInTime step
      (prefixCfg (some 2) [] xs.reverse) (some (prefixCfg none xs []))
      (xs.length+1) := by
    simpa using restoring xs.reverse []
  have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
    (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hr (discarding rest xs.reverse)) hf
  have ht :
      (Polynomial.X + 2 : Polynomial Nat).eval (BitstringEncoding.delimit xs ++ rest).length =
        (xs.length+1) + ((rest.length+1) + (xs.length+1)) := by
    simp [BitstringEncoding.length_delimit] <;> omega
  rw [ht]
  exact h


/-- The certified prefix machine supplies the missing projection operation,
without assuming closure under general machine composition. -/
theorem prefix_projection_polytime :
    IsPolyTime (Prod.fst : List Bool × List Bool → List Bool) :=
  ⟨prefixProjectionCertificate⟩


/-! Compose the previously verified prefix algorithm with an arbitrary
polynomial-time decision machine. The two auxiliary Boolean stacks are
disjoint from the decision machine's stacks. The old machine is simulated
one statement per step, so no general composition axiom is needed. -/

private abbrev prefixSimGamma (M : Turing.FinTM2) : Sum Bool M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private abbrev prefixSimStacks (M : Turing.FinTM2) (inp tmp : List Bool)
    (T : (k : M.K) → List (M.Γ k)) :
    (k : Sum Bool M.K) → List (prefixSimGamma M k)
  | .inl false => inp
  | .inl true => tmp
  | .inr k => T k

private theorem prefix_sim_update_old (M : Turing.FinTM2)
    (inp tmp : List Bool) (T : (k : M.K) → List (M.Γ k))
    (k : M.K) (v : List (M.Γ k)) :
    Function.update (prefixSimStacks M inp tmp T) (Sum.inr k) v =
      prefixSimStacks M inp tmp (Function.update T k v) := by
  funext j
  cases j with
  | inl b => cases b <;> simp [prefixSimStacks, Function.update] <;> rfl
  | inr j =>
    by_cases h : j = k
    · subst j
      rw [Function.update_self]
      change v = Function.update T k v k
      rw [Function.update_self]
    · simp [prefixSimStacks, Function.update, h] <;> rfl

private theorem prefix_sim_update_input (M : Turing.FinTM2)
    (inp tmp : List Bool) (T : (k : M.K) → List (M.Γ k))
    (v : List Bool) :
    Function.update (prefixSimStacks M inp tmp T) (Sum.inl false) v =
      prefixSimStacks M v tmp T := by
  funext j
  cases j with
  | inl b => cases b <;> simp [prefixSimStacks, Function.update] <;> rfl
  | inr j => simp [prefixSimStacks, Function.update] <;> rfl

private theorem prefix_sim_update_temp (M : Turing.FinTM2)
    (inp tmp : List Bool) (T : (k : M.K) → List (M.Γ k))
    (v : List Bool) :
    Function.update (prefixSimStacks M inp tmp T) (Sum.inl true) v =
      prefixSimStacks M inp v T := by
  funext j
  cases j with
  | inl b => cases b <;> simp [prefixSimStacks, Function.update] <;> rfl
  | inr j => simp [prefixSimStacks, Function.update] <;> rfl

private def prefixSimStmt (M : Turing.FinTM2) :
    Turing.TM2.Stmt M.Γ M.Λ M.σ →
    Turing.TM2.Stmt (prefixSimGamma M) (Sum (Fin 3) M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.inr k) (fun v => f v.2) (prefixSimStmt M q)
  | .peek k f q => .peek (.inr k) (fun v b => (v.1, f v.2 b)) (prefixSimStmt M q)
  | .pop k f q => .pop (.inr k) (fun v b => (v.1, f v.2 b)) (prefixSimStmt M q)
  | .load f q => .load (fun v => (v.1, f v.2)) (prefixSimStmt M q)
  | .branch f q r => .branch (fun v => f v.2) (prefixSimStmt M q) (prefixSimStmt M r)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

private def prefixSimCfg (M : Turing.FinTM2) (b : Option Bool)
    (inp tmp : List Bool) (c : M.Cfg) :
    Turing.TM2.Cfg (prefixSimGamma M) (Sum (Fin 3) M.Λ) (Option Bool × M.σ) :=
  ⟨c.l.map Sum.inr, (b, c.var), prefixSimStacks M inp tmp c.stk⟩

/-- Exact local simulation of every instruction of an arbitrary decision machine. -/
private theorem prefix_sim_aux (M : Turing.FinTM2)
    (q : Turing.TM2.Stmt M.Γ M.Λ M.σ)
    (b : Option Bool) (inp tmp : List Bool)
    (v : M.σ) (T : (k : M.K) → List (M.Γ k)) :
    Turing.TM2.stepAux (prefixSimStmt M q) (b,v) (prefixSimStacks M inp tmp T) =
      prefixSimCfg M b inp tmp (Turing.TM2.stepAux q v T) := by
  induction q generalizing v T with
  | push k f q ih =>
    simp only [prefixSimStmt, Turing.TM2.stepAux]
    change Turing.TM2.stepAux (prefixSimStmt M q) (b,v)
      (Function.update (prefixSimStacks M inp tmp T) (Sum.inr k) (f v :: T k)) = _
    rw [prefix_sim_update_old]
    exact ih _ _
  | peek k f q ih =>
    exact ih _ _
  | pop k f q ih =>
    simp only [prefixSimStmt, Turing.TM2.stepAux]
    change Turing.TM2.stepAux (prefixSimStmt M q) (b, f v (T k).head?)
      (Function.update (prefixSimStacks M inp tmp T) (Sum.inr k) (T k).tail) = _
    rw [prefix_sim_update_old]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases h : f v <;>
      simp [prefixSimStmt, Turing.TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

private noncomputable abbrev prefixVerifierMachine (M : Turing.FinTM2)
    (e : M.Γ M.k₀ ≃ Bool) : Turing.FinTM2 := by
  letI : Fintype M.K := M.kFin
  letI : Fintype M.Λ := M.ΛFin
  letI : Fintype M.σ := M.σFin
  exact {
    K := Sum Bool M.K
    k₀ := .inl false
    k₁ := .inr M.k₁
    Γ := prefixSimGamma M
    Λ := Sum (Fin 3) M.Λ
    main := .inl 0
    σ := Option Bool × M.σ
    initialState := (none, M.initialState)
    Γk₀Fin := (inferInstance : Fintype Bool)
    m := fun l => match l with
      | .inr q => prefixSimStmt M (M.m q)
      | .inl p =>
        if p = 0 then
          .pop (.inl false) (fun v b => (b, v.2))
            (.branch (fun v => v.1 == some true)
              (.pop (.inl false) (fun v b => (b, v.2))
                (.push (.inl true) (fun v => v.1.getD false)
                  (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 0)))))
              (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 1))))
        else if p = 1 then
          .pop (.inl false) (fun v b => (b,v.2))
            (.branch (fun v => v.1.isSome)
              (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 1)))
              (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 2))))
        else
          .pop (.inl true) (fun v b => (b,v.2))
            (.branch (fun v => v.1.isSome)
              (.push (.inr M.k₀) (fun v => e.symm (v.1.getD false))
                (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 2))))
              (.load (fun _ => (none,M.initialState)) (.goto (fun _ => .inr M.main)))) }

private theorem prefix_sim_step (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (c : M.Cfg) :
    (prefixVerifierMachine M e).step (prefixSimCfg M none [] [] c) =
      (M.step c).map (prefixSimCfg M none [] []) := by
  rcases c with ⟨l,v,T⟩
  cases l with
  | none => rfl
  | some l =>
    change some (Turing.TM2.stepAux (prefixSimStmt M (M.m l)) (none,v)
        (prefixSimStacks M [] [] T)) =
      some (prefixSimCfg M none [] [] (Turing.TM2.stepAux (M.m l) v T))
    exact congrArg some (prefix_sim_aux M (M.m l) none [] [] v T)

private theorem prefix_sim_bind (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (c : Option M.Cfg) :
    (c.map (prefixSimCfg M none [] [])).bind (prefixVerifierMachine M e).step =
      (c.bind M.step).map (prefixSimCfg M none [] []) := by
  cases c with
  | none => rfl
  | some c => exact prefix_sim_step M e c

/-- Full preservation of the original machine's number of simulated steps. -/
private theorem prefix_sim_iterate (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (n : Nat) (c : Option M.Cfg) :
    (fun z : Option (prefixVerifierMachine M e).Cfg =>
      z.bind (prefixVerifierMachine M e).step)^[n] (c.map (prefixSimCfg M none [] [])) =
      ((fun z : Option M.Cfg => z.bind M.step)^[n] c).map (prefixSimCfg M none [] []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact prefix_sim_bind M e _

private theorem prefix_input_update (M : Turing.FinTM2)
    (inp inp' : List (M.Γ M.k₀)) :
    Function.update (Turing.initList M inp).stk M.k₀ inp' =
      (Turing.initList M inp').stk := by
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, Function.update, h]

private def prefixPrepCfg (M : Turing.FinTM2) (p : Fin 3)
    (inp tmp : List Bool) (old : List (M.Γ M.k₀)) :
    Turing.TM2.Cfg (prefixSimGamma M) (Sum (Fin 3) M.Λ) (Option Bool × M.σ) :=
  ⟨some (.inl p), (none,M.initialState),
    prefixSimStacks M inp tmp (Turing.initList M old).stk⟩

/-- Prefix processing is a linear-time front end of the actual decision machine. -/
private noncomputable def prefix_prep_steps (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (xs rest : List Bool) :
    StateTransition.EvalsToInTime (prefixVerifierMachine M e).step
      (prefixPrepCfg M 0 (BitstringEncoding.delimit xs ++ rest) [] [])
      (some (prefixSimCfg M none [] []
        (Turing.initList M (xs.map e.symm)))) (2*xs.length+rest.length+3) := by
  let step := (prefixVerifierMachine M e).step
  have one (a b : (prefixVerifierMachine M e).Cfg) (h : step a = some b) :
      StateTransition.EvalsToInTime step a (some b) 1 :=
    ⟨⟨1, h⟩, le_rfl⟩
  have readStep (b : Bool) (rest tmp : List Bool) :
      step (prefixPrepCfg M 0 (true::b::rest) tmp []) =
        some (prefixPrepCfg M 0 rest (b::tmp) []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux, prefixSimStacks,
      Function.update, prefix_sim_update_input, prefix_sim_update_temp] <;> rfl
  have readEnd (rest tmp : List Bool) :
      step (prefixPrepCfg M 0 (false::rest) tmp []) =
        some (prefixPrepCfg M 1 rest tmp []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_input, prefixSimStacks] <;> rfl
  have discardStep (b : Bool) (rest tmp : List Bool) :
      step (prefixPrepCfg M 1 (b::rest) tmp []) =
        some (prefixPrepCfg M 1 rest tmp []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_input, prefixSimStacks] <;> rfl
  have discardEnd (tmp : List Bool) :
      step (prefixPrepCfg M 1 [] tmp []) =
        some (prefixPrepCfg M 2 [] tmp []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_input, prefixSimStacks] <;> rfl
  have inputTop (old : List (M.Γ M.k₀)) :
      (Turing.initList M old).stk M.k₀ = old := by
    simp [Turing.initList]
  have restoreStep (b : Bool) (tmp : List Bool) (old : List (M.Γ M.k₀)) :
      step (prefixPrepCfg M 2 [] (b::tmp) old) =
        some (prefixPrepCfg M 2 [] tmp (e.symm b::old)) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_temp, prefix_sim_update_old, prefix_input_update,
      prefixSimStacks, inputTop] <;> rfl
  have restoreEnd (old : List (M.Γ M.k₀)) :
      step (prefixPrepCfg M 2 [] [] old) =
        some (prefixSimCfg M none [] [] (Turing.initList M old)) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux, prefixSimCfg,
      prefix_sim_update_temp, prefixSimStacks, Turing.initList] <;> rfl
  have reading (ys rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixPrepCfg M 0 (BitstringEncoding.delimit ys ++ rest) tmp [])
        (some (prefixPrepCfg M 1 rest (ys.reverse ++ tmp) [])) (ys.length+1) := by
    induction ys generalizing tmp with
    | nil => simpa [BitstringEncoding.delimit] using one _ _ (readEnd rest tmp)
    | cons b ys ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (readStep b (BitstringEncoding.delimit ys ++ rest) tmp))
        (ih (b::tmp))
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc,
        Nat.add_assoc] using h
  have discarding (rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixPrepCfg M 1 rest tmp []) (some (prefixPrepCfg M 2 [] tmp []))
        (rest.length+1) := by
    induction rest with
    | nil => exact one _ _ (discardEnd tmp)
    | cons b rest ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (discardStep b rest tmp)) ih
      simpa [Nat.add_assoc] using h
  have restoring (tmp : List Bool) (old : List (M.Γ M.k₀)) :
      StateTransition.EvalsToInTime step
        (prefixPrepCfg M 2 [] tmp old)
        (some (prefixSimCfg M none [] []
          (Turing.initList M (tmp.reverse.map e.symm ++ old)))) (tmp.length+1) := by
    induction tmp generalizing old with
    | nil => simpa using one _ _ (restoreEnd old)
    | cons b tmp ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (restoreStep b tmp old)) (ih (e.symm b::old))
      simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc] using h
  have hr := reading xs rest []
  have hd := discarding rest xs.reverse
  have hf := restoring xs.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hr hf
  have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
    (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hr hd) hf
  convert h using 1 <;> omega

private theorem prefix_verifier_init (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (xs : List Bool) :
    Turing.initList (prefixVerifierMachine M e) xs = prefixPrepCfg M 0 xs [] [] := by
  unfold Turing.initList prefixPrepCfg
  congr 1
  funext k
  cases k with
  | inl b => cases b <;> rfl
  | inr k =>
    by_cases h : k = M.k₀
    · subst k
      simp [prefixSimStacks, prefixVerifierMachine, Turing.initList] <;> rfl
    · simp [prefixSimStacks, prefixVerifierMachine, Turing.initList, h] <;> rfl

private theorem prefix_verifier_halt (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (xs : List (M.Γ M.k₁)) :
    Turing.haltList (prefixVerifierMachine M e) xs =
      prefixSimCfg M none [] [] (Turing.haltList M xs) := by
  unfold Turing.haltList prefixSimCfg
  congr 1
  funext k
  cases k with
  | inl b => cases b <;> rfl
  | inr k =>
    by_cases h : k = M.k₁
    · subst k
      simp [prefixSimStacks, prefixVerifierMachine]
    · simp [prefixSimStacks, prefixVerifierMachine, h]

private theorem prefix_poly_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    gcongr

set_option maxHeartbeats 1500000 in
/-- Concrete preprocessing followed by the supplied decision machine.
The time bound includes both preprocessing and the original machine. -/
noncomputable def prefixVerifierCertificate (L : DecisionProblem)
    (d : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) L) :
    Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) (fun z => L z.1) := by
  let M := d.tm
  let e := d.inputAlphabet
  let step := (prefixVerifierMachine M e).step
  refine {
    tm := prefixVerifierMachine M e
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := d.outputAlphabet
    time := Polynomial.X + 2 + d.time
    outputsFun := ?_ }
  intro z
  let xs := BitstringEncoding.bitEncode z.1
  let rest := BitstringEncoding.bitEncode z.2
  let input := BitstringEncoding.delimit xs ++ rest
  let out := (BitstringEncoding.bitEncode (L z.1)).map d.outputAlphabet.symm
  change StateTransition.EvalsToInTime step
    (Turing.initList (prefixVerifierMachine M e) (input.map id))
    (some (Turing.haltList (prefixVerifierMachine M e) out))
    ((Polynomial.X + 2 + d.time).eval input.length)
  rw [List.map_id, prefix_verifier_init, prefix_verifier_halt]
  have hp := prefix_prep_steps M e xs rest
  have hd : StateTransition.EvalsToInTime M.step
      (Turing.initList M (xs.map e.symm))
      (some (Turing.haltList M out)) (d.time.eval xs.length) := d.outputsFun z.1
  have hs : StateTransition.EvalsToInTime step
      (prefixSimCfg M none [] [] (Turing.initList M (xs.map e.symm)))
      (some (prefixSimCfg M none [] [] (Turing.haltList M out)))
      (d.time.eval xs.length) := by
    refine ⟨⟨hd.steps, ?_⟩, hd.steps_le_m⟩
    have hi := prefix_sim_iterate M e hd.steps
      (some (Turing.initList M (xs.map e.symm)))
    have he : (fun z : Option M.Cfg => z.bind M.step)^[hd.steps]
        (some (Turing.initList M (xs.map e.symm))) = some (Turing.haltList M out) :=
      hd.evals_in_steps
    rw [he] at hi
    exact hi
  have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hp hs
  have hlen : input.length = 2*xs.length+rest.length+1 := by
    simp [input, BitstringEncoding.length_delimit] <;> omega
  have ht := prefix_poly_mono d.time (show xs.length ≤ input.length by omega)
  refine ⟨h.toEvalsTo, ?_⟩
  have hb := h.steps_le_m
  have htwo : (2 : Polynomial Nat).eval input.length = 2 := by norm_num
  simp only [Polynomial.eval_add, Polynomial.eval_X, htwo]
  omega

/-- The known inclusion, without postulating polynomial-time machine composition. -/
theorem p_subset_np_explicit : P ⊆ NP := by
  intro L hL
  change IsPolyTime L at hL
  rcases hL with ⟨d⟩
  refine ⟨0, (fun z : List Bool × List Bool => L z.1), ⟨prefixVerifierCertificate L d⟩, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact hx

/-- After the explicit inclusion, only the universal decision obligation remains. -/
theorem final_collapse_iff : P = NP ↔ UniversalPolyDecision := by
  rw [universal_iff]
  constructor
  · intro h
    rw [h]
  · intro h
    exact le_antisymm p_subset_np_explicit h


/-! Uniform exact representation: discharge the representation obligation
for every bounded verifier. The full prefix state space is finite, but
may be exponential. Its existence is not a polynomial-time certificate. -/

theorem words_mem_iff (n : Nat) (w : List Bool) :
    w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      cases b <;> simp [words, List.mem_append, List.mem_map, ih]

theorem words_length_exact (n : Nat) :
    (words n).length = treeNodes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words, List.length_cons, List.length_append, List.length_map,
      treeNodes, ih]
    omega

/-- Construct the states explicitly as all prefixes of bounded length.
This closes exact representability for every predicate, not the time bound. -/
theorem universal_bounded_representation (n : Nat) (R : List Bool → Bool) :
    ∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (∀ w, w.length ≤ n → accepts step out s w = R w) ∧
      k ≤ treeNodes n := by
  classical
  let B := (words n).toFinset
  let S := {w : List Bool // w ∈ B}
  letI : Fintype S := inferInstance
  let k := Fintype.card S
  let e : S ≃ Fin k := Fintype.equivFin S
  have memB (w : List Bool) : w ∈ B ↔ w.length ≤ n := by
    simpa [B] using words_mem_iff n w
  let root : S := ⟨[], (memB []).2 (by simp)⟩
  let step : Fin k → Bool → Fin k := fun a b =>
    if h : (e.symm a).val ++ [b] ∈ B then
      e ⟨(e.symm a).val ++ [b], h⟩
    else e root
  let out : Fin k → Bool := fun a => R (e.symm a).val
  have run (w : List Bool) (u : S) (h : u.val.length + w.length ≤ n) :
      (e.symm (w.foldl step (e u))).val = u.val ++ w := by
    induction w generalizing u with
    | nil => simp
    | cons b w ih =>
      have hb : u.val ++ [b] ∈ B := by
        apply (memB _).2
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega
      let v : S := ⟨u.val ++ [b], hb⟩
      have hs : step (e u) b = e v := by
        simp [step, v, hb]
      have hv : v.val.length + w.length ≤ n := by
        change (u.val ++ [b]).length + w.length ≤ n
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega
      rw [List.foldl_cons, hs, ih v hv]
      simp [v, List.append_assoc]
  refine ⟨k, step, out, e root, ?_, ?_⟩
  · intro w hw
    have hr := run w root (by simpa [root] using hw)
    change R (e.symm (w.foldl step (e root))).val = R w
    rw [hr]
    rfl
  · have hc : k = B.card := by
      change Fintype.card {w : List Bool // w ∈ B} = B.card
      simp
    rw [hc, ← words_length_exact n]
    exact List.toFinset_card_le _

/-- Connect the exact representation to the previously verified count
and table equations without assuming representability. -/
theorem universal_exact_table (n : Nat) (R : List Bool → Bool) :
    ∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (table step out n)[s.val] = count n R ∧
      (0 < (table step out n)[s.val] ↔
        ∃ w : List Bool, w.length ≤ n ∧ R w = true) ∧
      cells k n ≤ treeNodes n * (n+1) := by
  obtain ⟨k, step, out, s, hr, hk⟩ := universal_bounded_representation n R
  have ht := prior_table_exact_transport step out s n R hr
  refine ⟨k, step, out, s, ht.1, ht.2.1, ?_⟩
  rw [ht.2.2]
  exact Nat.mul_le_mul_right _ hk


/-! Connect the original weighted projection, bounded-state count, and
all general CNF decision paths on the same compact variable encoding.
The variable list avoids dependence on the largest numeric variable label. -/

def wordAssignment : List Nat → List Bool → Nat → Bool
  | v::vs, b::bs => Function.update (wordAssignment vs bs) v b
  | _, _ => fun _ => false

theorem word_assignment_map (vs : List Nat) (a : Nat → Bool)
    (v : Nat) (hv : v ∈ vs) :
    wordAssignment vs (vs.map a) v = a v := by
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    simp only [List.map_cons, wordAssignment]
    by_cases h : v = u
    · subst v
      simp
    · rw [Function.update_of_ne h]
      exact ih ((List.mem_cons.mp hv).resolve_left h)

def cnfWord (F : List (RClause Nat)) (w : List Bool) : Bool :=
  (w.length == (dpVariables F).length) &&
    F.all (fun c => c.any (fun l => wordAssignment (dpVariables F) w l.1 == l.2))

theorem cnf_word_correct (F : List (RClause Nat)) (w : List Bool) :
    cnfWord F w = true ↔
      w.length = (dpVariables F).length ∧
        cnfHolds (wordAssignment (dpVariables F) w) F := by
  simp [cnfWord, cnfHolds, clauseHolds]

theorem cnf_word_exists (F : List (RClause Nat)) :
    (∃ w : List Bool, w.length ≤ (dpVariables F).length ∧ cnfWord F w = true) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨w, hw, hr⟩
    exact ⟨_, ((cnf_word_correct F w).mp hr).2⟩
  · rintro ⟨a, ha⟩
    let w := (dpVariables F).map a
    have hw : w.length = (dpVariables F).length := by simp [w]
    refine ⟨w, hw.le, (cnf_word_correct F w).mpr ⟨hw, ?_⟩⟩
    intro c hc
    obtain ⟨l, hl, hv⟩ := ha c hc
    have hmem : l.1 ∈ dpVariables F := by
      apply List.mem_eraseDups.mpr
      exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
    exact ⟨l, hl, (word_assignment_map _ a _ hmem).trans hv⟩

/-- Rejecting all shorter witnesses makes the bounded count identical to
the original exact-length weighted elimination. -/
theorem count_exact_length (n : Nat) (R : List Bool → Bool)
    (h : ∀ w, w.length < n → R w = false) :
    count n R = sumBits n (fun w => if R w then 1 else 0) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h0 := h [] (by simp)
    have hf := ih (fun w => R (false::w)) (by
      intro w hw
      apply h
      simpa only [List.length_cons] using Nat.succ_lt_succ hw)
    have ht := ih (fun w => R (true::w)) (by
      intro w hw
      apply h
      simpa only [List.length_cons] using Nat.succ_lt_succ hw)
    simp only [count_split, sumBits, h0, Bool.false_eq_true, if_false, Nat.zero_add, hf, ht]

theorem cnf_word_count_projection (F : List (RClause Nat)) :
    count (dpVariables F).length (cnfWord F) =
      projectBits (dpVariables F).length (fun w => if cnfWord F w then 1 else 0) [] := by
  rw [projectBits_exact]
  simp only [List.append_nil]
  apply count_exact_length
  intro w hw
  cases h : cnfWord F w with
  | false => rfl
  | true =>
    have he := ((cnf_word_correct F w).mp h).1
    omega

theorem cnf_word_count_pos (F : List (RClause Nat)) :
    0 < count (dpVariables F).length (cnfWord F) ↔
      ∃ a : Nat → Bool, cnfHolds a F :=
  (count_pos _ _).trans (cnf_word_exists F)

/-- All previous exact decision paths on one compact witness predicate. -/
theorem cnf_word_all_deciders (F : List (RClause Nat)) :
    (generalSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (generalSATReduced F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (branchGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (paperReuseGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (dpVariables F).length ≤ cnfMass F := by
  have h := (cnf_word_count_pos F).symm
  exact ⟨(general_sat_correct F).trans h, (general_sat_reduced_correct F).trans h,
    (branch_general_correct F).trans h, (paper_reuse_general_correct F).trans h,
    dp_variables_length_le F⟩

/-- The complete finite table, weighted projection and general SAT decisions
agree; the proven cost is the actual explicit cell bound, not polytime. -/
theorem cnf_word_all_tables (F : List (RClause Nat)) :
    ∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (table step out (dpVariables F).length)[s.val] =
        projectBits (dpVariables F).length (fun w => if cnfWord F w then 1 else 0) [] ∧
      (paperReuseGeneralSAT F = true ↔
        0 < (table step out (dpVariables F).length)[s.val]) ∧
      cells k (dpVariables F).length ≤
        treeNodes (dpVariables F).length * ((dpVariables F).length+1) := by
  obtain ⟨k, step, out, s, hc, hd, hb⟩ :=
    universal_exact_table (dpVariables F).length (cnfWord F)
  refine ⟨k, step, out, s, hc.trans (cnf_word_count_projection F), ?_, hb⟩
  rw [hc]
  exact (cnf_word_all_deciders F).2.2.2.1

/-- Transfer a genuinely certified encoded CNF implementation back to the
universal witness decision problem. No runtime assertion is inferred merely
from agreement of the four decision paths. -/
theorem prior_general_cnf_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hreduction : ∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (htime : IsPolyTime (fun x => paperReuseGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ htime
  intro x
  exact (paper_reuse_general_correct (encode x)).trans (hreduction x)


/-! Final integrated audit. All components are applications of the existing
audited theorems, with their original assumptions and cost models preserved. -/

/-- A single certificate for arbitrary finite CNF: all solver decisions,
exact counting/projection, a finite table, and the previous work bounds. -/
theorem final_integrated_general_sat (F : List (RClause Nat)) :
    (generalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (generalSATReduced F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (branchGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (paperReuseGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (paperReuseGeneralSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    count (dpVariables F).length (cnfWord F) =
      projectBits (dpVariables F).length (fun w => if cnfWord F w then 1 else 0) [] ∧
    (dpVariables F).length ≤ cnfMass F ∧
    branchStackMass (dpVariables F) F ≤ (cnfMass F+1)*cnfMass F ∧
    paperReuseCharge (dpVariables F) F ≤
      paperReuseVisits (dpVariables F) F * massCost (cnfMass F) ∧
    dpTotalWork F ≤ massCost (cnfMass F) + 1 +
      cnfMass F * massCost (dpPeak (dpVariables F) F) ∧
    (∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (table step out (dpVariables F).length)[s.val] =
        count (dpVariables F).length (cnfWord F) ∧
      cells k (dpVariables F).length ≤
        treeNodes (dpVariables F).length * ((dpVariables F).length+1)) := by
  have ha := cnf_word_all_deciders F
  have hb := prior_cnf_all_paths F
  obtain ⟨k, step, out, s, hc, _, hcells⟩ :=
    universal_exact_table (dpVariables F).length (cnfWord F)
  exact ⟨general_sat_correct F, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.1,
    cnf_word_count_projection F, ha.2.2.2.2, hb.2.2.2.1,
    hb.2.2.2.2.1, hb.2.2.2.2.2, ⟨k, step, out, s, hc, hcells⟩⟩

/-- The exact remaining machine-certificate condition, stated as a uniform
existence theorem for polynomial-time decision procedures. This is an
equivalence, not an assertion that the right-hand condition holds. -/
theorem final_integrated_complexity_iff :
    P = NP ↔
      ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
        IsPolyTime R →
        ∃ D : List Bool → Bool, IsPolyTime D ∧
          ∀ x, D x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  rw [final_collapse_iff]
  constructor
  · intro h p R hR
    refine ⟨(fun x => decide (0 < count (p.eval x.length) (fun w => R (x,w)))),
      h p R hR, ?_⟩
    intro x
    rw [decide_eq_true_eq, count_pos]
  · intro h p R hR
    obtain ⟨D, hD, hcorrect⟩ := h p R hR
    exact exact_decider_transport p R D hD hcorrect



/-! Original BUSY finite-CNF interface, matching main/Lean.lean at
1ced590fffb59a4ec7db9aff49a45af4295ebcf2. Import only its definitions
and exactness, not the assumed existence of its ETH backend. -/

abbrev PriorFiniteCNF (n : Nat) := List (List (Fin n × Bool))

def priorFiniteEval {n : Nat} (F : PriorFiniteCNF n)
    (a : Fin n → Bool) : Bool :=
  F.all fun c => c.any fun l => a l.1 == l.2

noncomputable def priorFiniteCount {n : Nat} (F : PriorFiniteCNF n) : Nat := by
  classical
  exact (Finset.univ.filter (fun a : Fin n → Bool => priorFiniteEval F a = true)).card

def priorNatCNF {n : Nat} (F : PriorFiniteCNF n) : List (RClause Nat) :=
  F.map (fun c => c.map (fun l => (l.1.val, l.2)))

theorem prior_finite_eval_iff {n : Nat} (F : PriorFiniteCNF n)
    (a : Nat → Bool) :
    priorFiniteEval F (fun i => a i.val) = true ↔ cnfHolds a (priorNatCNF F) := by
  constructor
  · intro h
    have h' : ∀ c ∈ F, ∃ l ∈ c, a l.1.val = l.2 := by
      simpa [priorFiniteEval] using h
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, he⟩ := h' d hd
    exact ⟨(l.1.val,l.2), List.mem_map.mpr ⟨l,hl,rfl⟩, he⟩
  · intro h
    have h' : ∀ c ∈ F, ∃ l ∈ c, a l.1.val = l.2 := by
      intro c hc
      have hm : c.map (fun l => (l.1.val,l.2)) ∈ priorNatCNF F :=
        List.mem_map.mpr ⟨c,hc,rfl⟩
      obtain ⟨l,hl,he⟩ := h _ hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      exact ⟨u,hu,he⟩
    simpa [priorFiniteEval] using h'

theorem prior_finite_count_pos {n : Nat} (F : PriorFiniteCNF n) :
    0 < priorFiniteCount F ↔ ∃ a : Nat → Bool, cnfHolds a (priorNatCNF F) := by
  classical
  unfold priorFiniteCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    have h := (Finset.mem_filter.mp ha).2
    let a' : Nat → Bool := fun v => if hv : v < n then a ⟨v,hv⟩ else false
    have he : (fun i : Fin n => a' i.val) = a := by
      funext i
      simp [a', i.isLt]
    refine ⟨a', (prior_finite_eval_iff F a').mp ?_⟩
    rw [he]
    exact h
  · rintro ⟨a,ha⟩
    exact ⟨fun i => a i.val, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (prior_finite_eval_iff F a).mpr ha⟩⟩

/-- Reconnect the original exact count to every audited general SAT path.
The counts may differ by free-variable multiplicity, but positivity agrees. -/
theorem prior_finite_final_connection {n : Nat} (F : PriorFiniteCNF n) :
    (generalSAT (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) ∧
    (generalSATReduced (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) ∧
    (branchGeneralSAT (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) ∧
    (paperReuseGeneralSAT (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) := by
  have h := (prior_finite_count_pos F).symm
  exact ⟨(general_sat_correct _).trans h, (general_sat_reduced_correct _).trans h,
    (branch_general_correct _).trans h, (paper_reuse_general_correct _).trans h⟩

end StructuralPNP


/- Source: research/StructuralReduction.lean; blob cbdb2106fc74544a2788b15fbe24791346b401bd -/
namespace StructuralPNP
open ComplexityTheory

theorem structural_unit_exact (F : List (RClause Nat)) (v : Nat) (b : Bool)
    (hu : [(v,b)] ∈ F) :
    (∃ a : Nat → Bool, cnfHolds a (restrictCNF v b F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Function.update a v b, (restrict_cnf_correct a v b F).mp ha⟩
  · rintro ⟨a, ha⟩
    have hb : a v = b := by simpa [clauseHolds] using ha _ hu
    have hupdate : cnfHolds (Function.update a v (a v)) F := by simpa using ha
    exact ⟨a, (restrict_cnf_correct a v b F).mpr (by simpa [hb] using hupdate)⟩

theorem structural_pure_exact (F : List (RClause Nat)) (v : Nat) (b : Bool)
    (hp : ∀ c ∈ F, (v,!b) ∉ c) :
    (∃ a : Nat → Bool, cnfHolds a (restrictCNF v b F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Function.update a v b, (restrict_cnf_correct a v b F).mp ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, (restrict_cnf_correct a v b F).mpr ?_⟩
    intro c hc
    obtain ⟨⟨u,s⟩, hm, hs⟩ := ha c hc
    by_cases huv : u = v
    · subst u
      have hnot := hp c hc
      have hsign : s = b := by
        cases s <;> cases b <;> simp_all
      subst s
      exact ⟨(v,b), hm, by simp⟩
    · exact ⟨(u,s), hm, by simpa [Function.update_of_ne huv] using hs⟩

theorem structural_branch_exact (F : List (RClause Nat)) (v : Nat) :
    ((∃ a : Nat → Bool, cnfHolds a (restrictCNF v false F)) ∨
      (∃ a : Nat → Bool, cnfHolds a (restrictCNF v true F))) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · exact ⟨Function.update a v false, (restrict_cnf_correct a v false F).mp ha⟩
    · exact ⟨Function.update a v true, (restrict_cnf_correct a v true F).mp ha⟩
  · rintro ⟨a,ha⟩
    have hu : cnfHolds (Function.update a v (a v)) F := by simpa using ha
    cases hb : a v
    · left
      exact ⟨a, (restrict_cnf_correct a v false F).mpr (by simpa [hb] using hu)⟩
    · right
      exact ⟨a, (restrict_cnf_correct a v true F).mpr (by simpa [hb] using hu)⟩

/-- Structural decision: forced values, pure signs, then residual merging.
The base case uses the previously verified complete solver. -/
def structuralSolve : List Nat → List (RClause Nat) → Bool
  | [], F => paperReuseGeneralSAT F
  | v::vs, F =>
    if [(v,false)] ∈ F then structuralSolve vs (restrictCNF v false F)
    else if [(v,true)] ∈ F then structuralSolve vs (restrictCNF v true F)
    else if F.all (fun c => decide ((v,true) ∉ c)) then
      structuralSolve vs (restrictCNF v false F)
    else if F.all (fun c => decide ((v,false) ∉ c)) then
      structuralSolve vs (restrictCNF v true F)
    else
      let A := restrictCNF v false F
      let B := restrictCNF v true F
      if A = B then structuralSolve vs A
      else structuralSolve vs A || structuralSolve vs B

theorem structural_solve_correct (vs : List Nat) (F : List (RClause Nat)) :
    structuralSolve vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil => exact paper_reuse_general_correct F
  | cons v vs ih =>
    by_cases h0 : [(v,false)] ∈ F
    · simpa only [structuralSolve, if_pos h0, ih] using structural_unit_exact F v false h0
    · by_cases h1 : [(v,true)] ∈ F
      · simpa only [structuralSolve, if_neg h0, if_pos h1, ih] using structural_unit_exact F v true h1
      · by_cases hp0 : F.all (fun c => decide ((v,true) ∉ c)) = true
        · have hp : ∀ c ∈ F, (v,!false) ∉ c := by simpa using hp0
          simpa only [structuralSolve, if_neg h0, if_neg h1, if_pos hp0, ih] using structural_pure_exact F v false hp
        · by_cases hp1 : F.all (fun c => decide ((v,false) ∉ c)) = true
          · have hp : ∀ c ∈ F, (v,!true) ∉ c := by simpa using hp1
            simpa only [structuralSolve, if_neg h0, if_neg h1, if_neg hp0, if_pos hp1, ih] using structural_pure_exact F v true hp
          · by_cases he : restrictCNF v false F = restrictCNF v true F
            · have hb := structural_branch_exact F v
              rw [← he, or_self] at hb
              simpa only [structuralSolve, if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_pos he, ih] using hb
            · simpa only [structuralSolve, if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_neg he, Bool.or_eq_true, ih] using structural_branch_exact F v

def structuralGeneralSAT (F : List (RClause Nat)) : Bool :=
  let G := dpClean F
  structuralSolve (dpVariables G) G

theorem structural_general_correct (F : List (RClause Nat)) :
    structuralGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  unfold structuralGeneralSAT
  rw [structural_solve_correct]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mp ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mpr ha⟩

theorem structural_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => structuralGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (structural_general_correct (encode x)).trans (hc x)


end StructuralPNP


/- Source: research/AdaptiveSAT.lean; blob 49e76014acdecd672e020f7b2686c25f372f6b35 -/
namespace StructuralPNP
open ComplexityTheory

/-- Recompute the pivot at every residual: unit literals first, then pure
literals, then a remaining variable. This avoids the old fixed-order delay. -/
def adaptivePivot (F : List (RClause Nat)) : Nat :=
  let vs := dpVariables F
  let unit := vs.find? (fun v => decide ([(v,false)] ∈ F ∨ [(v,true)] ∈ F))
  let pure := vs.find? (fun v =>
    F.all (fun c => decide ((v,true) ∉ c)) ||
    F.all (fun c => decide ((v,false) ∉ c)))
  unit.getD (pure.getD (vs.headD 0))

def adaptiveStep (v : Nat) (go : List (RClause Nat) → Bool)
    (F : List (RClause Nat)) : Bool :=
  if [] ∈ F then false
  else if F.isEmpty then true
  else if [(v,false)] ∈ F then go (restrictCNF v false F)
  else if [(v,true)] ∈ F then go (restrictCNF v true F)
  else if F.all (fun c => decide ((v,true) ∉ c)) then
    go (restrictCNF v false F)
  else if F.all (fun c => decide ((v,false) ∉ c)) then
    go (restrictCNF v true F)
  else
    let A := restrictCNF v false F
    let B := restrictCNF v true F
    if A = B then go A else go A || go B

/-- One step preserves exact SAT decision for every pivot, not just the
heuristic choice. No complexity bound is inferred from this identity. -/
theorem adaptive_step_correct (v : Nat) (go : List (RClause Nat) → Bool)
    (F : List (RClause Nat))
    (ih : ∀ G, go G = true ↔ ∃ a : Nat → Bool, cnfHolds a G) :
    adaptiveStep v go F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  by_cases he : [] ∈ F
  · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
      rintro ⟨a, ha⟩
      simpa [clauseHolds] using ha [] he
    simp [adaptiveStep, he, hn]
  · by_cases hz : F.isEmpty = true
    · cases F <;> simp_all [adaptiveStep, cnfHolds]
    · simp only [adaptiveStep, if_neg he, if_neg hz]
      by_cases h0 : [(v,false)] ∈ F
      · simpa only [if_pos h0, ih] using structural_unit_exact F v false h0
      · by_cases h1 : [(v,true)] ∈ F
        · simpa only [if_neg h0, if_pos h1, ih] using structural_unit_exact F v true h1
        · by_cases hp0 : F.all (fun c => decide ((v,true) ∉ c)) = true
          · have hp : ∀ c ∈ F, (v,!false) ∉ c := by simpa using hp0
            simpa only [if_neg h0, if_neg h1, if_pos hp0, ih] using structural_pure_exact F v false hp
          · by_cases hp1 : F.all (fun c => decide ((v,false) ∉ c)) = true
            · have hp : ∀ c ∈ F, (v,!true) ∉ c := by simpa using hp1
              simpa only [if_neg h0, if_neg h1, if_neg hp0, if_pos hp1, ih] using structural_pure_exact F v true hp
            · by_cases hEq : restrictCNF v false F = restrictCNF v true F
              · have hb := structural_branch_exact F v
                rw [← hEq, or_self] at hb
                simpa only [if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_pos hEq, ih] using hb
              · simpa only [if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_neg hEq, Bool.or_eq_true, ih] using structural_branch_exact F v

/-- Explicit termination fuel; the existing exact solver is a safe fallback
if fuel is exhausted. Correctness holds even for arbitrary fuel. -/
def adaptiveSolve : Nat → List (RClause Nat) → Bool
  | 0, F => paperReuseGeneralSAT F
  | n+1, F => adaptiveStep (adaptivePivot F) (adaptiveSolve n) F

theorem adaptive_solve_correct (fuel : Nat) (F : List (RClause Nat)) :
    adaptiveSolve fuel F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction fuel generalizing F with
  | zero => exact paper_reuse_general_correct F
  | succ n ih =>
    exact adaptive_step_correct (adaptivePivot F) (adaptiveSolve n) F ih

def adaptiveGeneralSAT (F : List (RClause Nat)) : Bool :=
  let G := dpClean F
  adaptiveSolve (dpVariables G).length G

theorem adaptive_general_correct (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  unfold adaptiveGeneralSAT
  rw [adaptive_solve_correct]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mp ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mpr ha⟩

theorem adaptive_agrees_with_original (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = paperReuseGeneralSAT F := by
  have h := (adaptive_general_correct F).trans (paper_reuse_general_correct F).symm
  cases ha : adaptiveGeneralSAT F <;> cases hb : paperReuseGeneralSAT F <;> simp_all

theorem adaptive_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => adaptiveGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (adaptive_general_correct (encode x)).trans (hc x)

def AdaptiveUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => adaptiveGeneralSAT (encode x))

theorem adaptive_conditional_collapse (h : AdaptiveUniformCertificate) :
    P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact adaptive_final_transport p R encode hc ht

example : adaptiveGeneralSAT [] = true := by decide
example : adaptiveGeneralSAT [[]] = false := by decide
example : adaptiveGeneralSAT [[(1,true)],[(1,false)]] = false := by decide
example : adaptiveGeneralSAT [[(1,true),(1,false)]] = true := by decide
example : adaptiveGeneralSAT [[(1,true),(2,true)],[(1,false),(2,true)],
    [(1,true),(2,false)],[(1,false),(2,false)]] = false := by decide


end StructuralPNP


/- Source: research/GeometricSAT.lean; blob c4cc719776a4f52877d87450b004a8f03f218827 -/
namespace StructuralPNP
open ComplexityTheory

/-- Integer coordinates of a Boolean cube vertex. -/
def geoBit (a : Nat → Bool) (i : Nat) : Int :=
  if a i then 1 else 0

/-- Signed left side of the clause's linear inequality. -/
def geoAffine (x : Nat → Int) : RClause Nat → Int
  | [] => 0
  | (i,b)::cs => (if b then x i else -x i) + geoAffine x cs

/-- Number of negative literal occurrences, as an integer. -/
def geoNeg : RClause Nat → Int
  | [] => 0
  | (_,b)::cs => (if b then 0 else 1) + geoNeg cs

def geoScore (a : Nat → Bool) : RClause Nat → Int
  | [] => 0
  | (i,b)::cs => (if a i = b then 1 else 0) + geoScore a cs

theorem geo_score_nonnegative (a : Nat → Bool) (c : RClause Nat) :
    0 ≤ geoScore a c := by
  induction c with
  | nil => simp [geoScore]
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    by_cases h : a i = b <;> simp [geoScore,h] <;> omega

theorem geo_score_positive (a : Nat → Bool) (c : RClause Nat) :
    1 ≤ geoScore a c ↔ clauseHolds a c := by
  induction c with
  | nil => simp [geoScore,clauseHolds]
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    have hm : clauseHolds a ((i,b)::cs) ↔ a i = b ∨ clauseHolds a cs := by
      simp [clauseHolds]
    rw [hm, ← ih]
    have hn := geo_score_nonnegative a cs
    by_cases h : a i = b
    · simp [geoScore,h] <;> omega
    · simp [geoScore,h]

theorem geo_affine_score (a : Nat → Bool) (c : RClause Nat) :
    geoAffine (geoBit a) c + geoNeg c = geoScore a c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    cases b <;> cases h : a i <;>
      simp [geoAffine,geoNeg,geoScore,geoBit,h] <;> omega

theorem geo_clause_iff (a : Nat → Bool) (c : RClause Nat) :
    1 - geoNeg c ≤ geoAffine (geoBit a) c ↔ clauseHolds a c := by
  rw [← geo_score_positive a c]
  have h := geo_affine_score a c
  omega

/-- Only integer cube vertices count; fractional LP feasibility is not used. -/
def geoFeasible (F : List (RClause Nat)) : Prop :=
  ∃ x : Nat → Int, (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ c ∈ F, 1 - geoNeg c ≤ geoAffine x c

theorem geo_cnf_iff (F : List (RClause Nat)) :
    geoFeasible F ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨x,hb,hr⟩
    let a : Nat → Bool := fun i => decide (x i = 1)
    have hx : geoBit a = x := by
      funext i
      rcases hb i with h | h <;> simp [geoBit,a,h]
    refine ⟨a,?_⟩
    intro c hc
    apply (geo_clause_iff a c).mp
    rw [hx]
    exact hr c hc
  · rintro ⟨a,ha⟩
    refine ⟨geoBit a,?_,?_⟩
    · intro i
      cases h : a i <;> simp [geoBit,h]
    · intro c hc
      exact (geo_clause_iff a c).mpr (ha c hc)

/-- Fixing a coordinate is exactly the original residual CNF restriction. -/
theorem geo_face_exact (F : List (RClause Nat)) (v : Nat) (b : Bool) :
    geoFeasible (restrictCNF v b F) ↔
      ∃ a : Nat → Bool, cnfHolds a F ∧ a v = b := by
  rw [geo_cnf_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨Function.update a v b,(restrict_cnf_correct a v b F).mp ha,by simp⟩
  · rintro ⟨a,ha,hb⟩
    have hu : cnfHolds (Function.update a v (a v)) F := by simpa using ha
    exact ⟨a,(restrict_cnf_correct a v b F).mpr (by simpa [hb] using hu)⟩

theorem geo_split_exact (F : List (RClause Nat)) (v : Nat) :
    (geoFeasible (restrictCNF v false F) ∨
      geoFeasible (restrictCNF v true F)) ↔ geoFeasible F := by
  rw [geo_cnf_iff,geo_cnf_iff,geo_cnf_iff]
  exact structural_branch_exact F v

theorem geo_adaptive_correct (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = true ↔ geoFeasible F :=
  (adaptive_general_correct F).trans (geo_cnf_iff F).symm

/-- Connect an actual polynomial-time geometric decision procedure, if
provided, directly to the existing P=NP characterization. -/
theorem geo_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, geoFeasible (encode x) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => adaptiveGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (geo_adaptive_correct (encode x)).trans (hc x)

def GeoUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, geoFeasible (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => adaptiveGeneralSAT (encode x))

theorem geo_certificate_from_adaptive
    (h : AdaptiveUniformCertificate) : GeoUniformCertificate := by
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact ⟨encode,fun x => (geo_cnf_iff (encode x)).trans (hc x),ht⟩

theorem GEO_P_EQ_NP_FROM_CERTIFICATE (h : GeoUniformCertificate) : P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact geo_decider_transport p R encode hc ht

end StructuralPNP


/- Source: research/FinalSATGuarantee.lean; blob 78402d8b84d02f051c7fc608de22277e58936808 -/
namespace StructuralPNP
open ComplexityTheory

def finalSAT (F : List (RClause Nat)) : Bool :=
  paperReuseGeneralSAT F

theorem final_sat_exact (F : List (RClause Nat)) :
    finalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  paper_reuse_general_correct F

theorem final_unsat_exact (F : List (RClause Nat)) :
    finalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F :=
  (paper_general_final F).2.1

theorem final_sat_geometric (F : List (RClause Nat)) :
    finalSAT F = true ↔ geoFeasible F :=
  (final_sat_exact F).trans (geo_cnf_iff F).symm

theorem final_sat_adaptive (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = finalSAT F :=
  adaptive_agrees_with_original F

theorem final_sat_visit_bound (F : List (RClause Nat)) :
    paperReuseVisits (dpVariables F) F + 1 ≤
      2 ^ ((dpVariables F).length + 1) := by
  calc
    _ ≤ treeNodes (dpVariables F).length + 1 :=
      Nat.add_le_add_right
        ((paper_reuse_visits_le_branch _ _).trans (branch_visits_bound _ _)) 1
    _ = _ := treeNodes_exact _

theorem final_sat_charge_bound (F : List (RClause Nat)) :
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) :=
  (paper_general_final F).2.2.2.2

/-- Polynomial size-charge on any class with a proven polynomial visit bound.
This does not assert such a bound for unrestricted CNF, nor a TM2 runtime. -/
theorem final_sat_polynomial_charge_of_visits
    (F : List (RClause Nat)) (d : Nat)
    (h : paperReuseVisits (dpVariables F) F ≤ (cnfMass F + 1)^d) :
    paperReuseCharge (dpVariables F) F ≤
      (cnfMass F + 1)^d * massCost (cnfMass F) :=
  (paper_reuse_charge_bound _ _).trans (Nat.mul_le_mul_right _ h)

theorem final_sat_all_guarantees (F : List (RClause Nat)) :
    (finalSAT F = true ↔ geoFeasible F) ∧
    (finalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    adaptiveGeneralSAT F = finalSAT F ∧
    paperReuseVisits (dpVariables F) F + 1 ≤
      2 ^ ((dpVariables F).length + 1) ∧
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) :=
  ⟨final_sat_geometric F, final_unsat_exact F, final_sat_adaptive F,
    final_sat_visit_bound F, final_sat_charge_bound F⟩

theorem final_sat_pnp_connection (h : GeoUniformCertificate) : P = NP :=
  GEO_P_EQ_NP_FROM_CERTIFICATE h

end StructuralPNP


/- Source: research/ProjectedSAT.lean; blob 34afd16b8fbe387b546a947e102f7b5c265ed57b -/
namespace StructuralPNP

/-- A tautological row imposes no constraint on the Boolean cube. -/
def projectionClean (F : List (RClause Nat)) : List (RClause Nat) :=
  F.filter (fun c => !(c.any (fun l => decide ((l.1,!l.2) ∈ c))))

theorem projection_clean_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (projectionClean F) ↔ cnfHolds a F := by
  unfold projectionClean
  constructor
  · intro h c hc
    by_cases ht : c.any (fun l => decide ((l.1,!l.2) ∈ c)) = true
    · have hx : ∃ l ∈ c, (l.1,!l.2) ∈ c := by simpa using ht
      obtain ⟨⟨i,b⟩,hl,hr⟩ := hx
      by_cases hb : a i = b
      · exact ⟨(i,b),hl,hb⟩
      · have hn : a i = !b := by
          cases b <;> cases ha : a i <;> simp_all
        exact ⟨(i,!b),hr,hn⟩
    · exact h c (List.mem_filter.mpr ⟨hc,by simp [ht]⟩)
  · intro h c hc
    exact h c (List.mem_filter.mp hc).1

def projectionStep (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  projectionClean (dpEliminate v F)

theorem projection_pointwise (a : Nat → Bool) (v : Nat) (F : List (RClause Nat)) :
    cnfHolds a (projectionStep v F) ↔
      ∃ b : Bool, cnfHolds (Function.update a v b) F :=
  (projection_clean_exact a (dpEliminate v F)).trans
    ((dp_clean_correct a (dpRaw v F)).trans (dp_raw_pointwise a v F))

theorem projection_step_exact (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (projectionStep v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := (projection_pointwise a v F).mp ha
    exact ⟨Function.update a v b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(projection_pointwise a v F).mpr ⟨a v,by simpa using ha⟩⟩

theorem projection_geo_exact (v : Nat) (F : List (RClause Nat)) :
    geoFeasible (projectionStep v F) ↔ geoFeasible F :=
  (geo_cnf_iff _).trans ((projection_step_exact v F).trans (geo_cnf_iff F).symm)

theorem projection_cover (v : Nat) (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ v::vs) :
    ∀ c ∈ projectionStep v F, ∀ l ∈ c, l.1 ∈ vs := by
  intro c hc l hl
  unfold projectionStep projectionClean at hc
  exact dp_eliminate_cover v vs F h c (List.mem_filter.mp hc).1 l hl

def projectionSolve : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F => if [] ∈ F then false else projectionSolve vs (projectionStep v F)

theorem projection_solve_exact (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ vs) :
    projectionSolve vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil =>
    cases F with
    | nil => simp [projectionSolve, cnfHolds]
    | cons c cs =>
      constructor
      · simp [projectionSolve]
      · rintro ⟨a,ha⟩
        obtain ⟨l,hl,_⟩ := ha c (by simp)
        have hh := h c (by simp) l hl
        simp at hh
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [projectionSolve,he,hn]
    · rw [projectionSolve,if_neg he,ih _ (projection_cover v vs F h),projection_step_exact]

def projectedGeneralSAT (F : List (RClause Nat)) : Bool :=
  projectionSolve (dpVariables F) F

theorem projected_general_exact (F : List (RClause Nat)) :
    projectedGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  apply projection_solve_exact
  intro c hc l hl
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem projected_agrees_original (F : List (RClause Nat)) :
    projectedGeneralSAT F = paperReuseGeneralSAT F := by
  have h := (projected_general_exact F).trans (paper_reuse_general_correct F).symm
  cases hp : projectedGeneralSAT F <;> cases ho : paperReuseGeneralSAT F <;> simp_all

theorem projected_geometric_exact (F : List (RClause Nat)) :
    projectedGeneralSAT F = true ↔ geoFeasible F :=
  (projected_general_exact F).trans (geo_cnf_iff F).symm


end StructuralPNP


/- Source: research/ProjectionLowerBound.lean; blob 628c37cefab6f3b1ba8f29d5b5c2c9a4ede5f056 -/
namespace StructuralPNP

/-- A compact selector system: some selected pair has both coordinates true. -/
def pairTarget {n : Nat} (a : Fin n × Bool → Bool) : Prop :=
  ∃ i : Fin n, a (i,false) = true ∧ a (i,true) = true

theorem selector_projection_exact {n : Nat} (a : Fin n × Bool → Bool) :
    (∃ s : Fin n → Bool, (∃ i, s i = true) ∧
      ∀ i, s i = true → a (i,false) = true ∧ a (i,true) = true) ↔
    pairTarget a := by
  classical
  constructor
  · rintro ⟨s,⟨i,hi⟩,hs⟩
    exact ⟨i,hs i hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨fun j => decide (j = i),⟨i,by simp⟩,?_⟩
    intro j hj
    have hji : j = i := of_decide_eq_true hj
    simpa [hji] using hi

def pairBad {n : Nat} (s : Fin n → Bool) (p : Fin n × Bool) : Bool :=
  decide (p.2 ≠ s p.1)

theorem pair_bad_not_target {n : Nat} (s : Fin n → Bool) :
    ¬ pairTarget (pairBad s) := by
  rintro ⟨i,h0,h1⟩
  cases hi : s i <;> simp [pairBad,hi] at h0 h1

theorem pair_bad_union_target {n : Nat} (s t : Fin n → Bool) (h : s ≠ t) :
    pairTarget (fun p => pairBad s p || pairBad t p) := by
  classical
  have hd : ∃ i, s i ≠ t i := by
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  obtain ⟨i,hi⟩ := hd
  refine ⟨i,?_⟩
  cases hs : s i <;> cases ht : t i <;> simp_all [pairBad]

theorem clause_false_on_union {V : Type} (a b : V → Bool) (c : RClause V)
    (ha : ¬ clauseHolds a c) (hb : ¬ clauseHolds b c) :
    ¬ clauseHolds (fun v => a v || b v) c := by
  rintro ⟨l,hl,hv⟩
  have h0 : a l.1 ≠ l.2 := fun he => ha ⟨l,hl,he⟩
  have h1 : b l.1 ≠ l.2 := fun he => hb ⟨l,hl,he⟩
  cases hA : a l.1 <;> cases hB : b l.1 <;> cases hL : l.2 <;>
    simp_all

/-- Any explicit CNF over the surviving coordinates representing the
projected selector system needs at least 2^n distinct clauses.
This is a representation lower bound, not a lower bound on all SAT solvers. -/
theorem projection_cnf_lower (n : Nat) (F : List (RClause (Fin n × Bool)))
    (h : ∀ a, cnfHolds a F ↔ pairTarget a) :
    2^n ≤ F.toFinset.card := by
  classical
  have badClause (s : Fin n → Bool) :
      ∃ c ∈ F, ¬ clauseHolds (pairBad s) c := by
    by_contra hn
    push_neg at hn
    exact pair_bad_not_target s ((h _).mp hn)
  let e : (Fin n → Bool) → {c : RClause (Fin n × Bool) // c ∈ F.toFinset} :=
    fun s => ⟨Classical.choose (badClause s),
      List.mem_toFinset.mpr (Classical.choose_spec (badClause s)).1⟩
  have he (s : Fin n → Bool) : ¬ clauseHolds (pairBad s) (e s).val :=
    (Classical.choose_spec (badClause s)).2
  have hinj : Function.Injective e := by
    intro s t heq
    by_contra hne
    have hc : (e s).val = (e t).val := congrArg Subtype.val heq
    have ht := he t
    rw [← hc] at ht
    have hu := pair_bad_union_target s t hne
    have hf := (h _).mpr hu
    have hm : (e s).val ∈ F := List.mem_toFinset.mp (e s).property
    exact clause_false_on_union _ _ _ (he s) ht (hf _ hm)
  have hcard := Fintype.card_le_of_injective e hinj
  have hdom : Fintype.card (Fin n → Bool) = 2^n := by simp
  have hcod : Fintype.card {c : RClause (Fin n × Bool) // c ∈ F.toFinset} =
      F.toFinset.card := Fintype.card_coe _
  rw [hdom, hcod] at hcard
  exact hcard

theorem projection_cnf_length_lower (n : Nat) (F : List (RClause (Fin n × Bool)))
    (h : ∀ a, cnfHolds a F ↔ pairTarget a) :
    2^n ≤ F.length :=
  (projection_cnf_lower n F h).trans (List.toFinset_card_le _)


end StructuralPNP


/- Source: research/FinalPNP.lean; blob e8794ca5c22f8f6151d6a32666cd90dbd113a3ad -/
namespace StructuralPNP
open ComplexityTheory

/-- Exact composition with the actual projected solver. IsPolyTime is
a property of a function (existence of a machine), not a bound on
the running time of a particular Lean implementation. -/
def ProjectedUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, geoFeasible (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => projectedGeneralSAT (encode x))

theorem projected_polytime_agrees (encode : List Bool → List (RClause Nat)) :
    IsPolyTime (fun x => projectedGeneralSAT (encode x)) ↔
    IsPolyTime (fun x => paperReuseGeneralSAT (encode x)) := by
  have he : (fun x => projectedGeneralSAT (encode x)) =
      (fun x => paperReuseGeneralSAT (encode x)) :=
    funext (fun x => projected_agrees_original (encode x))
  rw [he]

theorem projected_certificate_iff_geo :
    ProjectedUniformCertificate ↔ GeoUniformCertificate := by
  have he (encode : List Bool → List (RClause Nat)) :
      (fun x => projectedGeneralSAT (encode x)) =
        (fun x => adaptiveGeneralSAT (encode x)) :=
    funext (fun x => (projected_agrees_original (encode x)).trans
      (adaptive_agrees_with_original (encode x)).symm)
  constructor
  · intro h p R hR
    obtain ⟨encode,hc,ht⟩ := h p R hR
    rw [he encode] at ht
    exact ⟨encode,hc,ht⟩
  · intro h p R hR
    obtain ⟨encode,hc,ht⟩ := h p R hR
    rw [← he encode] at ht
    exact ⟨encode,hc,ht⟩

theorem projected_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, geoFeasible (encode x) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => projectedGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (projected_geometric_exact (encode x)).trans (hc x)

theorem PNP_FROM_PROJECTED_CERTIFICATE (h : ProjectedUniformCertificate) :
    P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact projected_final_transport p R encode hc ht

/-- Necessity only: assuming P=NP gives a polynomial decision D.
The constant-formula encoder below uses D itself, so it is NOT
an independent reduction or a construction of a SAT breakthrough. -/
theorem projected_certificate_of_pnp (h : P = NP) :
    ProjectedUniformCertificate := by
  intro p R hR
  obtain ⟨D,ht,hc⟩ := final_integrated_complexity_iff.mp h p R hR
  let encode : List Bool → List (RClause Nat) :=
    fun x => if D x then [] else [[]]
  have htrue : projectedGeneralSAT [] = true := by decide
  have hfalse : projectedGeneralSAT [[]] = false := by decide
  have he : (fun x => projectedGeneralSAT (encode x)) = D := by
    funext x
    cases hd : D x <;> simp [encode,hd,htrue,hfalse]
  refine ⟨encode,?_,?_⟩
  · intro x
    rw [← projected_geometric_exact (encode x)]
    change (fun y => projectedGeneralSAT (encode y)) x = true ↔ _
    rw [he]
    exact hc x
  · rw [he]
    exact ht

theorem FINAL_PNP_IFF_PROJECTED_CERTIFICATE :
    P = NP ↔ ProjectedUniformCertificate :=
  ⟨projected_certificate_of_pnp,PNP_FROM_PROJECTED_CERTIFICATE⟩

end StructuralPNP


/- Source: research/OptimizedKSAT.lean; blob 92c8ca2bc537656ebbd7a9f09d7361f4b7f324ac -/
namespace StructuralPNP

/-- Subsumption, exact on every assignment. -/
def fastSubsumes (c d : RClause Nat) : Bool :=
  c.all (fun l => decide (l ∈ d))

theorem fast_subsumes_sound (a : Nat → Bool) (c d : RClause Nat)
    (h : fastSubsumes c d = true) :
    clauseHolds a c → clauseHolds a d := by
  have hs : ∀ l ∈ c, l ∈ d := by simpa [fastSubsumes] using h
  rintro ⟨l,hl,he⟩
  exact ⟨l,hs l hl,he⟩

def fastInsert (c : RClause Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  if F.any (fun d => fastSubsumes d c) then F
  else c :: F.filter (fun d => !(fastSubsumes c d))

theorem fast_insert_exact (a : Nat → Bool) (c : RClause Nat) (F : List (RClause Nat)) :
    cnfHolds a (fastInsert c F) ↔ cnfHolds a (c::F) := by
  by_cases h : F.any (fun d => fastSubsumes d c) = true
  · have hex : ∃ d ∈ F, fastSubsumes d c = true := by simpa using h
    obtain ⟨d,hd,hsub⟩ := hex
    simp only [fastInsert,if_pos h]
    constructor
    · intro hf e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact fast_subsumes_sound a d c hsub (hf d hd)
      · exact hf e he
    · intro hf e he
      exact hf e (List.mem_cons.mpr (Or.inr he))
  · simp only [fastInsert,if_neg h]
    constructor
    · intro hf e he
      have hc := hf c (by simp)
      rcases List.mem_cons.mp he with he | he
      · simpa [he] using hc
      · by_cases hs : fastSubsumes c e = true
        · exact fast_subsumes_sound a c e hs hc
        · exact hf e (List.mem_cons.mpr (Or.inr
            (List.mem_filter.mpr ⟨he,by simp [hs]⟩)))
    · intro hf e he
      rcases List.mem_cons.mp he with he | he
      · exact hf e (List.mem_cons.mpr (Or.inl he))
      · exact hf e (List.mem_cons.mpr (Or.inr (List.mem_filter.mp he).1))

def fastReduce (F : List (RClause Nat)) : List (RClause Nat) :=
  F.foldr fastInsert []

theorem fast_reduce_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (fastReduce F) ↔ cnfHolds a F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change cnfHolds a (fastInsert c (fastReduce F)) ↔ cnfHolds a (c::F)
    rw [fast_insert_exact]
    constructor
    · intro h e he
      rcases List.mem_cons.mp he with he | he
      · exact h e (List.mem_cons.mpr (Or.inl he))
      · have ht : cnfHolds a (fastReduce F) := fun d hd =>
          h d (List.mem_cons.mpr (Or.inr hd))
        exact ih.mp ht e he
    · intro h e he
      rcases List.mem_cons.mp he with he | he
      · exact h e (List.mem_cons.mpr (Or.inl he))
      · have ht : cnfHolds a F := fun d hd =>
          h d (List.mem_cons.mpr (Or.inr hd))
        exact ih.mpr ht e he

def fastClean (F : List (RClause Nat)) : List (RClause Nat) :=
  fastReduce (projectionClean (dpClean F))

theorem fast_clean_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (fastClean F) ↔ cnfHolds a F :=
  (fast_reduce_exact _ _).trans ((projection_clean_exact _ _).trans (dp_clean_correct _ _))

theorem fast_clean_sat (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (fastClean F)) ↔
    ∃ a : Nat → Bool, cnfHolds a F :=
  ⟨fun ⟨a,h⟩ => ⟨a,(fast_clean_exact a F).mp h⟩,
   fun ⟨a,h⟩ => ⟨a,(fast_clean_exact a F).mpr h⟩⟩

/-- Connected components in the clause-variable incidence graph.
The disjointness check below is independently sufficient for correctness. -/
def fastTouches (S : List Nat) (c : RClause Nat) : Bool :=
  c.any (fun l => decide (l.1 ∈ S))

def fastReach (F : List (RClause Nat)) (S : List Nat) : List Nat :=
  (S ++ dpVariables (F.filter (fastTouches S))).eraseDups

def fastSeed (F : List (RClause Nat)) : List Nat :=
  (F.headD []).map Prod.fst

def fastCut (F : List (RClause Nat)) : List Nat :=
  (List.range F.length).foldl (fun S _ => fastReach F S) (fastSeed F)

def fastLeft (F : List (RClause Nat)) : List (RClause Nat) :=
  F.filter (fastTouches (fastCut F))

def fastRight (F : List (RClause Nat)) : List (RClause Nat) :=
  F.filter (fun c => !(fastTouches (fastCut F) c))

def fastDisjoint (A B : List (RClause Nat)) : Bool :=
  (dpVariables A).all (fun v => decide (v ∉ dpVariables B))

theorem fast_mem_vars (F : List (RClause Nat)) (c : RClause Nat)
    (hc : c ∈ F) (l : Nat × Bool) (hl : l ∈ c) :
    l.1 ∈ dpVariables F := by
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem fast_partition_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a F ↔ cnfHolds a (fastLeft F) ∧ cnfHolds a (fastRight F) := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_filter.mp hc).1,
      fun c hc => h c (List.mem_filter.mp hc).1⟩
  · rintro ⟨hA,hB⟩ c hc
    by_cases ht : fastTouches (fastCut F) c = true
    · exact hA c (List.mem_filter.mpr ⟨hc,ht⟩)
    · exact hB c (List.mem_filter.mpr ⟨hc,by simp [ht]⟩)

theorem fast_components_exact (A B : List (RClause Nat))
    (hd : fastDisjoint A B = true) :
    ((∃ a : Nat → Bool, cnfHolds a A) ∧
     (∃ b : Nat → Bool, cnfHolds b B)) ↔
      ∃ a : Nat → Bool, cnfHolds a A ∧ cnfHolds a B := by
  have hdis : ∀ v ∈ dpVariables A, v ∉ dpVariables B := by
    simpa [fastDisjoint] using hd
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let x : Nat → Bool := fun v => if v ∈ dpVariables A then a v else b v
    refine ⟨x,?_,?_⟩
    · intro c hc
      obtain ⟨l,hl,he⟩ := ha c hc
      refine ⟨l,hl,?_⟩
      change (if l.1 ∈ dpVariables A then a l.1 else b l.1) = l.2
      rw [if_pos (fast_mem_vars A c hc l hl)]
      exact he
    · intro c hc
      obtain ⟨l,hl,he⟩ := hb c hc
      have hn : l.1 ∉ dpVariables A := fun hm =>
        hdis l.1 hm (fast_mem_vars B c hc l hl)
      refine ⟨l,hl,?_⟩
      change (if l.1 ∈ dpVariables A then a l.1 else b l.1) = l.2
      rw [if_neg hn]
      exact he
  · rintro ⟨a,ha,hb⟩
    exact ⟨⟨a,ha⟩,⟨a,hb⟩⟩

theorem fast_cut_exact (F : List (RClause Nat))
    (hd : fastDisjoint (fastLeft F) (fastRight F) = true) :
    ((∃ a : Nat → Bool, cnfHolds a (fastLeft F)) ∧
      (∃ b : Nat → Bool, cnfHolds b (fastRight F))) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  rw [fast_components_exact _ _ hd]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,(fast_partition_exact a F).mpr h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(fast_partition_exact a F).mp h⟩

/-- Prioritize units, then minimize the number of positive-negative pairs.
A pure variable has zero pairs. -/
def fastPairs (v : Nat) (F : List (RClause Nat)) : Nat :=
  (dpSide v true F).length * (dpSide v false F).length

def fastScore (F : List (RClause Nat)) (v : Nat) : Nat :=
  if [(v,false)] ∈ F ∨ [(v,true)] ∈ F then 0 else fastPairs v F + 1

def fastPivot (F : List (RClause Nat)) : Nat :=
  let vs := dpVariables F
  vs.foldl (fun best v => if fastScore F v < fastScore F best then v else best)
    (vs.headD 0)

def fastElim (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  if [(v,false)] ∈ F then restrictCNF v false F
  else if [(v,true)] ∈ F then restrictCNF v true F
  else if F.all (fun c => decide ((v,true) ∉ c)) then restrictCNF v false F
  else if F.all (fun c => decide ((v,false) ∉ c)) then restrictCNF v true F
  else projectionStep v F

theorem fast_elim_exact (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (fastElim v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  by_cases h0 : [(v,false)] ∈ F
  · simpa only [fastElim,if_pos h0] using structural_unit_exact F v false h0
  · by_cases h1 : [(v,true)] ∈ F
    · simpa only [fastElim,if_neg h0,if_pos h1] using structural_unit_exact F v true h1
    · by_cases hp0 : F.all (fun c => decide ((v,true) ∉ c)) = true
      · have hp : ∀ c ∈ F, (v,!false) ∉ c := by simpa using hp0
        simpa only [fastElim,if_neg h0,if_neg h1,if_pos hp0] using structural_pure_exact F v false hp
      · by_cases hp1 : F.all (fun c => decide ((v,false) ∉ c)) = true
        · have hp : ∀ c ∈ F, (v,!true) ∉ c := by simpa using hp1
          simpa only [fastElim,if_neg h0,if_neg h1,if_neg hp0,if_pos hp1] using structural_pure_exact F v true hp
        · simpa only [fastElim,if_neg h0,if_neg h1,if_neg hp0,if_neg hp1] using projection_step_exact v F

def fastSplitOK (A B : List (RClause Nat)) : Bool :=
  !A.isEmpty && !B.isEmpty && fastDisjoint A B

/-- Exact decision. Fuel is a structural termination device; the fallback
is exact variable elimination, not an oracle or an approximate answer. -/
def fastSolve : Nat → List (RClause Nat) → Bool
  | 0, F => projectedGeneralSAT F
  | n+1, F =>
    let G := fastClean F
    if [] ∈ G then false else if G.isEmpty then true else
      let A := fastLeft G
      let B := fastRight G
      if fastSplitOK A B then fastSolve n A && fastSolve n B
      else fastSolve n (fastElim (fastPivot G) G)

theorem fast_solve_exact (fuel : Nat) (F : List (RClause Nat)) :
    fastSolve fuel F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction fuel generalizing F with
  | zero => exact projected_general_exact F
  | succ n ih =>
    let G := fastClean F
    rw [← fast_clean_sat F]
    change (if [] ∈ G then false else if G.isEmpty then true else
      if fastSplitOK (fastLeft G) (fastRight G) then
        fastSolve n (fastLeft G) && fastSolve n (fastRight G)
      else fastSolve n (fastElim (fastPivot G) G)) = true ↔
        ∃ a : Nat → Bool, cnfHolds a G
    by_cases he : [] ∈ G
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a G := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [he,hn]
    · by_cases hz : G.isEmpty = true
      · have hg : G = [] := by
          cases hG : G with
          | nil => rfl
          | cons c cs => simp [hG] at hz
        simp [hg,cnfHolds]
      · by_cases hs : fastSplitOK (fastLeft G) (fastRight G) = true
        · have hd : fastDisjoint (fastLeft G) (fastRight G) = true := by
            simp only [fastSplitOK,Bool.and_eq_true] at hs
            tauto
          simpa only [if_neg he,if_neg hz,if_pos hs,Bool.and_eq_true,ih] using fast_cut_exact G hd
        · simpa only [if_neg he,if_neg hz,if_neg hs,ih] using fast_elim_exact (fastPivot G) G

def optimizedKSAT (F : List (RClause Nat)) : Bool :=
  fastSolve (2 * (dpVariables F).length + 1) F

theorem optimized_ksat_exact (F : List (RClause Nat)) :
    optimizedKSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  fast_solve_exact _ F

theorem optimized_ksat_original (F : List (RClause Nat)) :
    optimizedKSAT F = paperReuseGeneralSAT F := by
  have h := (optimized_ksat_exact F).trans (paper_reuse_general_correct F).symm
  cases ha : optimizedKSAT F <;> cases hb : paperReuseGeneralSAT F <;> simp_all

theorem optimized_ksat_geometry (F : List (RClause Nat)) :
    optimizedKSAT F = true ↔ geoFeasible F :=
  (optimized_ksat_exact F).trans (geo_cnf_iff F).symm

/-- Exact raw clause accounting: the number of pair combinations is at
most the square of the current clause count. No global polynomial claim. -/
theorem fast_side_bound (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    (dpSide v b F).length ≤ F.length := by
  simp only [dpSide,List.length_map]
  exact List.length_filter_le _ _

theorem fast_pairs_bound (v : Nat) (F : List (RClause Nat)) :
    fastPairs v F ≤ F.length * F.length :=
  Nat.mul_le_mul (fast_side_bound v true F) (fast_side_bound v false F)

theorem fast_raw_bound (v : Nat) (F : List (RClause Nat)) :
    (dpRaw v F).length ≤ F.length + F.length * F.length := by
  rw [dp_raw_size]
  have hz : (dpNeutral v F).length ≤ F.length := by
    simp only [dpNeutral,List.length_map]
    exact List.length_filter_le _ _
  exact Nat.add_le_add hz (fast_pairs_bound v F)

example : optimizedKSAT [[(1,true),(2,true)],[(1,false),(2,true)],
    [(1,true),(2,false)],[(1,false),(2,false)]] = false := by decide
example : optimizedKSAT [[(1,true),(2,true)],[(1,false),(2,true)],
    [(3,true)],[(4,false)]] = true := by decide

/-- Subsumption never increases clause count by more than the inserted clause. -/
theorem fast_insert_length_le (c : RClause Nat) (F : List (RClause Nat)) :
    (fastInsert c F).length ≤ F.length + 1 := by
  by_cases h : F.any (fun d => fastSubsumes d c) = true
  · simp [fastInsert,h]
  · simp only [fastInsert,if_neg h,List.length_cons]
    exact Nat.add_le_add_right (List.length_filter_le _ _) 1

theorem fast_reduce_length_le (F : List (RClause Nat)) :
    (fastReduce F).length ≤ F.length := by
  induction F with
  | nil => simp [fastReduce]
  | cons c F ih =>
    change (fastInsert c (fastReduce F)).length ≤ F.length + 1
    exact (fast_insert_length_le _ _).trans (Nat.add_le_add_right ih 1)

/-- Upper accounting for the two scans in every subsumption insertion.
Counts clause-pair comparisons, not the cost of comparing literals. -/
def fastReduceChecks : List (RClause Nat) → Nat
  | [] => 0
  | _::F => fastReduceChecks F + 2 * (fastReduce F).length

theorem fast_reduce_checks_bound (F : List (RClause Nat)) :
    fastReduceChecks F ≤ F.length * F.length := by
  induction F with
  | nil => simp [fastReduceChecks]
  | cons c F ih =>
    have h := fast_reduce_length_le F
    calc
      fastReduceChecks (c::F) ≤ F.length * F.length + 2 * F.length :=
        Nat.add_le_add ih (Nat.mul_le_mul_left 2 h)
      _ ≤ (c::F).length * (c::F).length := by
        simp only [List.length_cons]
        nlinarith

/-- Positive and negative non-tautological pivot sides are disjoint. -/
theorem fast_side_sum_bound (v : Nat) (F : List (RClause Nat)) :
    (dpSide v true F).length + (dpSide v false F).length ≤ F.length := by
  induction F with
  | nil => simp [dpSide]
  | cons c F ih =>
    by_cases ht : (v,true) ∈ c <;> by_cases hf : (v,false) ∈ c <;>
      simp [dpSide,ht,hf] at ih ⊢ <;> omega

theorem fast_pairs_quarter_bound (v : Nat) (F : List (RClause Nat)) :
    4 * fastPairs v F ≤ F.length * F.length := by
  let p := (dpSide v true F).length
  let q := (dpSide v false F).length
  have h : p+q ≤ F.length := fast_side_sum_bound v F
  have hsq : (p+q)*(p+q) ≤ F.length*F.length := Nat.mul_le_mul h h
  change 4 * (p*q) ≤ F.length*F.length
  have hmid : 4 * (p*q) ≤ (p+q)*(p+q) := by
    rcases le_total p q with hle | hle
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      nlinarith
  exact hmid.trans hsq


end StructuralPNP


/- Source: research/LogComponentReduction.lean; blob 6f01e8bdf333f8d7532a6065fd5975a80217c162 -/
namespace StructuralPNP

abbrev LCFormula := List (RClause Nat)
def lcSat (F : LCFormula) : Prop := ∃ a : Nat → Bool, cnfHolds a F
def lcWeight (F : LCFormula) : Nat := max 1 (cnfMass F)
def lcMass (Fs : List LCFormula) : Nat := (Fs.map lcWeight).sum

/-- Budgeted preprocessing: no unrestricted resolution. The weight
guard bounds the total materialized size, even after component splits. -/
def lcPlan (F : LCFormula) : List LCFormula :=
  let G := fastClean F
  if cnfMass G < cnfMass F then [G] else
  let A := fastLeft F
  let B := fastRight F
  if fastSplitOK A B = true ∧ lcWeight A + lcWeight B ≤ lcWeight F then [A,B]
  else
    let v := fastPivot F
    if fastPairs v F ≤ F.length then
      let H := fastClean (fastElim v F)
      if cnfMass H < cnfMass F ∧ H.all (fun c => decide (c.length ≤ 3)) = true then [H]
      else [F]
    else [F]

theorem lc_plan_exact (F : LCFormula) :
    (∀ G ∈ lcPlan F, lcSat G) ↔ lcSat F := by
  unfold lcPlan
  dsimp only
  split
  · simpa only [lcSat, List.mem_singleton, forall_eq] using fast_clean_sat F
  · split
    · rename_i h
      have hs := h.1
      have hd : fastDisjoint (fastLeft F) (fastRight F) = true := by
        simp only [fastSplitOK,Bool.and_eq_true] at hs
        tauto
      simpa [lcSat] using fast_cut_exact F hd
    · split
      · split
        · simpa only [lcSat, List.mem_singleton, forall_eq] using
            (fast_clean_sat (fastElim (fastPivot F) F)).trans
              (fast_elim_exact (fastPivot F) F)
        · simp
      · simp

theorem lc_plan_mass (F : LCFormula) : lcMass (lcPlan F) ≤ lcWeight F := by
  unfold lcPlan
  dsimp only
  split
  · rename_i h
    simp [lcMass,lcWeight]
    omega
  · split
    · rename_i h
      simpa [lcMass] using h.2
    · split
      · split
        · rename_i h
          simp [lcMass,lcWeight]
          have hh := h.1
          omega
        · simp [lcMass]
      · simp [lcMass]

def lcRound (Fs : List LCFormula) : List LCFormula := Fs.flatMap lcPlan

theorem lc_round_exact (Fs : List LCFormula) :
    (∀ G ∈ lcRound Fs, lcSat G) ↔ (∀ F ∈ Fs, lcSat F) := by
  constructor
  · intro h F hF
    apply (lc_plan_exact F).mp
    intro G hG
    exact h G (List.mem_flatMap.mpr ⟨F,hF,hG⟩)
  · intro h G hG
    obtain ⟨F,hF,hFG⟩ := List.mem_flatMap.mp hG
    exact (lc_plan_exact F).mpr (h F hF) G hFG

theorem lc_round_mass (Fs : List LCFormula) :
    lcMass (lcRound Fs) ≤ lcMass Fs := by
  induction Fs with
  | nil => simp [lcRound,lcMass]
  | cons F Fs ih =>
    simp only [lcRound,List.flatMap_cons,lcMass,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (lc_plan_mass F) ih

def lcReduce : Nat → List LCFormula → List LCFormula
  | 0, Fs => Fs
  | n+1, Fs => lcReduce n (lcRound Fs)

theorem lc_reduce_exact (n : Nat) (Fs : List LCFormula) :
    (∀ G ∈ lcReduce n Fs, lcSat G) ↔ (∀ F ∈ Fs, lcSat F) := by
  induction n generalizing Fs with
  | zero => rfl
  | succ n ih => exact (ih (lcRound Fs)).trans (lc_round_exact Fs)

theorem lc_reduce_mass (n : Nat) (Fs : List LCFormula) :
    lcMass (lcReduce n Fs) ≤ lcMass Fs := by
  induction n generalizing Fs with
  | zero => exact le_rfl
  | succ n ih => exact (ih (lcRound Fs)).trans (lc_round_mass Fs)

def lcOutput (F : LCFormula) : List LCFormula :=
  lcReduce (dpVariables F).length [F]

theorem lc_output_exact (F : LCFormula) :
    (∀ G ∈ lcOutput F, lcSat G) ↔ lcSat F := by
  simpa only [lcOutput,List.mem_singleton,forall_eq] using
    lc_reduce_exact (dpVariables F).length [F]

theorem lc_output_mass (F : LCFormula) :
    lcMass (lcOutput F) ≤ lcWeight F := by
  simpa [lcOutput,lcMass] using lc_reduce_mass (dpVariables F).length [F]

/-- Aggregate materialized input weight scanned over all rounds.
This is a size accounting model, not a Turing machine step count. -/
def lcScan : Nat → List LCFormula → Nat
  | 0, _ => 0
  | n+1, Fs => lcMass Fs + lcScan n (lcRound Fs)

theorem lc_scan_bound (n : Nat) (Fs : List LCFormula) :
    lcScan n Fs ≤ n * lcMass Fs := by
  induction n generalizing Fs with
  | zero => simp [lcScan]
  | succ n ih =>
    calc
      lcScan (n+1) Fs ≤ lcMass Fs + n * lcMass (lcRound Fs) :=
        Nat.add_le_add_left (ih _) _
      _ ≤ lcMass Fs + n * lcMass Fs :=
        Nat.add_le_add_left (Nat.mul_le_mul_left n (lc_round_mass Fs)) _
      _ = (n+1) * lcMass Fs := by rw [Nat.succ_mul]; omega

/-- A direct certificate for the remaining component size. -/
def lcSmall (b : Nat) (F : LCFormula) : Bool :=
  (lcOutput F).all (fun G => decide ((dpVariables G).length ≤ b))

theorem lc_small_sound (b : Nat) (F : LCFormula) (h : lcSmall b F = true) :
    ∀ G ∈ lcOutput F, (dpVariables G).length ≤ b := by
  simpa [lcSmall] using h

/-- For every 3-CNF with a successful logarithmic size certificate,
the total number of bounded witness slots is polynomial in input mass.
We count slots here, not the full machine time. -/
def lcSlots (Fs : List LCFormula) : Nat :=
  (Fs.map (fun F => 2 ^ (dpVariables F).length)).sum

theorem lc_slots_bound (Fs : List LCFormula) (b : Nat)
    (h : ∀ F ∈ Fs, (dpVariables F).length ≤ b) :
    lcSlots Fs ≤ lcMass Fs * 2^b := by
  induction Fs with
  | nil => simp [lcSlots,lcMass]
  | cons F Fs ih =>
    have hF := h F (by simp)
    have ht := ih (fun G hG => h G (by simp [hG]))
    have hp : 2 ^ (dpVariables F).length ≤ (2:Nat)^b :=
      Nat.pow_le_pow_right (by omega) hF
    have hw : (2:Nat)^b ≤ lcWeight F * 2^b := by
      have hz : 1 ≤ lcWeight F := by simp [lcWeight]
      simpa using Nat.mul_le_mul_right (2^b) hz
    simp only [lcSlots,lcMass,List.map_cons,List.sum_cons,Nat.add_mul] at *
    exact Nat.add_le_add (hp.trans hw) ht

theorem lc_output_slots (F : LCFormula) (b : Nat) (h : lcSmall b F = true) :
    lcSlots (lcOutput F) ≤ lcWeight F * 2^b :=
  (lc_slots_bound _ _ (lc_small_sound b F h)).trans
    (Nat.mul_le_mul_right _ (lc_output_mass F))

/-- Obstruction to pointwise independent factorization: a formula whose
assignments require x and y to agree cannot separate them into two
independent supports. This does not rule out SAT-only reductions. -/
theorem lc_mixing_obstruction (A B : LCFormula) (x y : Nat)
    (hd : fastDisjoint A B = true)
    (hx : x ∈ dpVariables A) (hy : y ∈ dpVariables B)
    (h0 : cnfHolds (fun _ => false) A ∧ cnfHolds (fun _ => false) B)
    (h1 : cnfHolds (fun _ => true) A ∧ cnfHolds (fun _ => true) B) :
    ∃ a : Nat → Bool, cnfHolds a A ∧ cnfHolds a B ∧ a x ≠ a y := by
  have hdis : ∀ v ∈ dpVariables A, v ∉ dpVariables B := by
    simpa [fastDisjoint] using hd
  let a : Nat → Bool := fun v => if v ∈ dpVariables A then false else true
  have hyn : y ∉ dpVariables A := fun hm => hdis y hm hy
  refine ⟨a,?_,?_,?_⟩
  · intro c hc
    obtain ⟨l,hl,he⟩ := h0.1 c hc
    refine ⟨l,hl,?_⟩
    change (if l.1 ∈ dpVariables A then false else true) = l.2
    rw [if_pos (fast_mem_vars A c hc l hl)]
    exact he
  · intro c hc
    obtain ⟨l,hl,he⟩ := h1.2 c hc
    have hn : l.1 ∉ dpVariables A := fun hm =>
      hdis l.1 hm (fast_mem_vars B c hc l hl)
    refine ⟨l,hl,?_⟩
    change (if l.1 ∈ dpVariables A then false else true) = l.2
    rw [if_neg hn]
    exact he
  · change (if x ∈ dpVariables A then false else true) ≠
        (if y ∈ dpVariables A then false else true)
    rw [if_pos hx,if_neg hyn]
    decide


/-- All positive and all negative triples on n distinct variables. -/
def lcDense (n : Nat) : LCFormula :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      (List.range n).flatMap fun k =>
        if i < j ∧ j < k then
          [[(i,true),(j,true),(k,true)],[(i,false),(j,false),(k,false)]]
        else []

/-- Regression cases: a split is allowed and a dense formula can stop. -/
example : lcPlan [[(0,true)],[(1,false)]] =
    [[[(0,true)]],[[(1,false)]]] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : lcPlan (lcDense 5) = [lcDense 5] := by decide

end StructuralPNP


/- Source: research/HemisphereSAT.lean; blob f1b0cc7f09889c63d83f7f65090f8479d0119241 -/
namespace StructuralPNP

def hemiPos : RClause Nat → Int
  | [] => 0
  | (_,b)::cs => (if b then 1 else 0) + hemiPos cs

def hemiDot (d : Nat → Bool) : RClause Nat → Int
  | [] => 0
  | (i,b)::cs => (if b then -geoBit d i else geoBit d i) + hemiDot d cs

def hemiComplement (d : Nat → Bool) : Nat → Bool := fun i => !d i

/-- The affine inequality in the supplied code, with literal occurrences
counted correctly even when a clause contains duplicate variables. -/
theorem hemi_dot_score (d : Nat → Bool) (c : RClause Nat) :
    hemiDot d c + hemiPos c = geoScore (hemiComplement d) c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    cases b <;> cases h : d i <;>
      simp [hemiDot,hemiPos,geoScore,geoBit,hemiComplement,h] <;> omega

theorem hemi_clause_exact (d : Nat → Bool) (c : RClause Nat) :
    1 - hemiPos c ≤ hemiDot d c ↔ clauseHolds (hemiComplement d) c := by
  rw [← geo_score_positive (hemiComplement d) c]
  have h := hemi_dot_score d c
  omega

def hemiCheck (d : Nat → Bool) (F : LCFormula) : Bool :=
  F.all (fun c => decide (1 - hemiPos c ≤ hemiDot d c))

theorem hemi_check_exact (d : Nat → Bool) (F : LCFormula) :
    hemiCheck d F = true ↔ cnfHolds (hemiComplement d) F := by
  simp only [hemiCheck,List.all_eq_true,decide_eq_true_eq,cnfHolds]
  exact ⟨fun h c hc => (hemi_clause_exact d c).mp (h c hc),
    fun h c hc => (hemi_clause_exact d c).mpr (h c hc)⟩

/-- A finite candidate search is a sound SAT certificate, not a
complete UNSAT certificate. -/
def hemiSearch (ds : List (Nat → Bool)) (F : LCFormula) : Bool :=
  ds.any (fun d => hemiCheck d F)

theorem hemi_search_sound (ds : List (Nat → Bool)) (F : LCFormula)
    (h : hemiSearch ds F = true) : lcSat F := by
  have hh : ∃ d ∈ ds, hemiCheck d F = true := by simpa [hemiSearch] using h
  obtain ⟨d,_,hd⟩ := hh
  exact ⟨hemiComplement d,(hemi_check_exact d F).mp hd⟩

/-- Safe fixed-budget heuristic plus exact complete fallback. -/
def hemiHybrid (ds : List (Nat → Bool)) (F : LCFormula) : Bool :=
  if hemiSearch ds F then true else optimizedKSAT F

theorem hemi_hybrid_exact (ds : List (Nat → Bool)) (F : LCFormula) :
    hemiHybrid ds F = true ↔ lcSat F := by
  by_cases h : hemiSearch ds F = true
  · simp [hemiHybrid,h,hemi_search_sound ds F h]
  · simpa only [hemiHybrid,if_neg h,lcSat] using optimized_ksat_exact F

def hemiFlipClause (c : RClause Nat) : RClause Nat :=
  c.map (fun l => (l.1,!l.2))

theorem hemi_flip_clause (a : Nat → Bool) (c : RClause Nat) :
    clauseHolds (hemiComplement a) c ↔ clauseHolds a (hemiFlipClause c) := by
  constructor
  · rintro ⟨⟨i,b⟩,hl,he⟩
    refine ⟨(i,!b),List.mem_map.mpr ⟨(i,b),hl,rfl⟩,?_⟩
    cases b <;> cases ha : a i <;> simp_all [hemiComplement]
  · rintro ⟨l,hl,he⟩
    obtain ⟨⟨i,b⟩,hm,hr⟩ := List.mem_map.mp hl
    subst l
    refine ⟨(i,b),hm,?_⟩
    cases b <;> cases ha : a i <;> simp_all [hemiComplement]

def hemiSymmetric (F : LCFormula) : Bool :=
  F.all (fun c => decide (hemiFlipClause c ∈ F))

theorem hemi_symmetry_preserves (F : LCFormula) (a : Nat → Bool)
    (h : hemiSymmetric F = true) (ha : cnfHolds a F) :
    cnfHolds (hemiComplement a) F := by
  have hs : ∀ c ∈ F, hemiFlipClause c ∈ F := by
    simpa [hemiSymmetric] using h
  intro c hc
  exact (hemi_flip_clause a c).mpr (ha _ (hs c hc))

/-- Complement symmetry permits fixing one coordinate, but only when
the formula is invariant under the complement. -/
theorem hemi_fix_exact (F : LCFormula) (v : Nat)
    (hs : hemiSymmetric F = true) :
    lcSat (restrictCNF v false F) ↔ lcSat F := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨Function.update a v false,(restrict_cnf_correct a v false F).mp ha⟩
  · rintro ⟨a,ha⟩
    have hx : ∃ b : Nat → Bool, cnfHolds b F ∧ b v = false := by
      cases h : a v
      · exact ⟨a,ha,h⟩
      · exact ⟨hemiComplement a,hemi_symmetry_preserves F a hs ha,by simp [hemiComplement,h]⟩
    obtain ⟨b,hb,hv⟩ := hx
    have hu : cnfHolds (Function.update b v (b v)) F := by simpa using hb
    exact ⟨b,(restrict_cnf_correct b v false F).mpr (by simpa [hv] using hu)⟩

/-- Symmetry is used before the previously verified size-budget plan.
The guard never permits increased materialized weight. -/
def hemiPlan (F : LCFormula) : List LCFormula :=
  let H := fastClean (restrictCNF ((dpVariables F).headD 0) false F)
  if hemiSymmetric F = true ∧ cnfMass H < cnfMass F then [H]
  else lcPlan F

theorem hemi_plan_exact (F : LCFormula) :
    (∀ G ∈ hemiPlan F, lcSat G) ↔ lcSat F := by
  unfold hemiPlan
  dsimp only
  split
  · rename_i h
    have he : lcSat (fastClean (restrictCNF ((dpVariables F).headD 0) false F)) ↔
        lcSat (restrictCNF ((dpVariables F).headD 0) false F) := fast_clean_sat _
    simpa only [List.mem_singleton,forall_eq] using
      he.trans (hemi_fix_exact F _ h.1)
  · exact lc_plan_exact F

theorem hemi_plan_mass (F : LCFormula) :
    lcMass (hemiPlan F) ≤ lcWeight F := by
  unfold hemiPlan
  dsimp only
  split
  · rename_i h
    change max 1 (cnfMass (fastClean (restrictCNF ((dpVariables F).headD 0) false F))) ≤ max 1 (cnfMass F)
    exact max_le_max le_rfl (Nat.le_of_lt h.2)
  · exact lc_plan_mass F

-- Counterexample to unconditional complement symmetry.
example : hemiSymmetric [[(0,true)]] = false := by decide
example : hemiSymmetric [[(0,true),(1,true)],[(0,false),(1,false)]] = true := by decide

end StructuralPNP


/- Source: research/PurePropagationPolyTime.lean; blob ee938961ed2d8fd3678f34555e7425f9f1e17046 -/
namespace PurePropagationPolyTime

abbrev Var := Nat
abbrev Val := Nat
abbrev DomainState := List (Var × List Val)

def domainMeasure (D : DomainState) : Nat :=
  D.foldl (fun acc pair => acc + pair.2.length) 0

structure PropagationEngine where
  step : DomainState → DomainState
  step_le : ∀ D, domainMeasure (step D) ≤ domainMeasure D

-- Count actual successful reductions, not an arbitrary existential witness.
def runCount (engine : PropagationEngine) (D : DomainState) : Nat × DomainState :=
  let E := engine.step D
  if h : domainMeasure E < domainMeasure D then
    let p := runCount engine E
    (p.1 + 1, p.2)
  else (0, D)
termination_by domainMeasure D

def runReduceOnly (engine : PropagationEngine) (D : DomainState) : DomainState :=
  (runCount engine D).2

theorem count_bound (engine : PropagationEngine) (D : DomainState) :
    (runCount engine D).1 ≤ domainMeasure D := by
  rw [runCount]
  split
  · rename_i h
    have ih := count_bound engine (engine.step D)
    simp only
    omega
  · simp
termination_by domainMeasure D

theorem fixed_measure (engine : PropagationEngine) (D : DomainState) :
    domainMeasure (engine.step (runReduceOnly engine D)) =
      domainMeasure (runReduceOnly engine D) := by
  unfold runReduceOnly
  rw [runCount]
  split
  · rename_i h
    exact fixed_measure engine (engine.step D)
  · rename_i h
    exact Nat.le_antisymm (engine.step_le D) (Nat.le_of_not_gt h)
termination_by domainMeasure D

def ValidInDomain (assign : Var → Val) (D : DomainState) : Prop :=
  ∀ v dom, (v, dom) ∈ D → assign v ∈ dom

theorem preserves (engine : PropagationEngine) (assign : Var → Val)
    (sound : ∀ D, ValidInDomain assign D → ValidInDomain assign (engine.step D))
    (D : DomainState) (h : ValidInDomain assign D) :
    ValidInDomain assign (runReduceOnly engine D) := by
  unfold runReduceOnly
  rw [runCount]
  split
  · exact preserves engine assign sound (engine.step D) (sound D h)
  · exact h
termination_by domainMeasure D

def isSolvedWithoutBranching (D : DomainState) : Bool :=
  D.all (fun p => p.2.length == 1)
def isContradiction (D : DomainState) : Bool :=
  D.any (fun p => p.2.isEmpty)

theorem contradiction_implies_unsat (assign : Var → Val) (D : DomainState)
    (h : isContradiction D = true) : ¬ ValidInDomain assign D := by
  intro hv
  unfold isContradiction at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨v, dom⟩, hm, he⟩ := h
  have hi := hv v dom hm
  simp at he
  subst dom
  simp at hi

def identityEngine : PropagationEngine := ⟨id, fun _ => Nat.le_refl _⟩
def unresolved : DomainState := [(0, [1,2])]

theorem incomplete_contract :
    runReduceOnly identityEngine unresolved = unresolved ∧
    isSolvedWithoutBranching unresolved = false ∧
    isContradiction unresolved = false := by
  constructor
  · unfold runReduceOnly
    rw [runCount]
    decide
  · decide

end PurePropagationPolyTime


/- Source: research/GeneralPropagation.lean; blob 505c7f1703ec807bcb20d99529699805e27c4742 -/
namespace GeneralPropagation

-- A generic decision interface, independent of Sudoku and CNF syntax.
structure Engine (Input State : Type) where
  init : Input → State
  step : State → State
  measure : State → Nat
  nonincrease : ∀ s, measure (step s) ≤ measure s
  accept : State → Bool
  reject : State → Bool

def reduce (e : Engine I S) (s : S) : S :=
  if h : e.measure (e.step s) < e.measure s then
    reduce e (e.step s)
  else s
termination_by e.measure s

def decision (e : Engine I S) (i : I) : Bool :=
  e.accept (reduce e (e.init i))

-- Semantic adequacy is explicit, not inferred from termination.
theorem transport (e : Engine I S) (P : I → Prop)
    (accept_sound : ∀ i, e.accept (reduce e (e.init i)) = true → P i)
    (reject_sound : ∀ i, e.reject (reduce e (e.init i)) = true → ¬ P i)
    (complete : ∀ i, e.accept (reduce e (e.init i)) = true ∨
      e.reject (reduce e (e.init i)) = true)
    (i : I) : decision e i = true ↔ P i := by
  constructor
  · exact accept_sound i
  · intro hp
    rcases complete i with ha | hr
    · exact ha
    · exact False.elim (reject_sound i hr hp)

-- A concrete UNSAT formula with no initial unit clause.
def bad (a b : Bool) : Bool :=
  (a || b) && (a || !b) && (!a || b) && (!a || !b)

theorem bad_unsat (a b : Bool) : bad a b = false := by
  cases a <;> cases b <;> decide

def clauses : List (List (Nat × Bool)) :=
  [[(0,true),(1,true)],[(0,true),(1,false)],
   [(0,false),(1,true)],[(0,false),(1,false)]]

theorem no_unit : clauses.all (fun c => c.length == 2) = true := by decide

end GeneralPropagation


/- Source: research/GeneralSudoku.lean; blob d588d09a19799bcf9f9abbe17074a377f0e3c01d -/

namespace GeneralSudoku

/-- Side length of a Sudoku with x by x blocks. -/
def side (x : Nat) : Nat := x*x

theorem side_succ (x : Nat) :
    side (x+1) = side x + 2*x + 1 := by
  unfold side
  ring

/-- A coordinate is represented by its block index and local index.
This avoids division and works uniformly at every positive block size. -/
abbrev Coord (x : Nat) := Fin x × Fin x
abbrev Board (x : Nat) := Coord x → Coord x → Coord x

def Valid {x : Nat} (B : Board x) : Prop :=
  (∀ r, Function.Injective (B r)) ∧
  (∀ c, Function.Injective (fun r => B r c)) ∧
  (∀ br bc : Fin x, Function.Injective
    (fun p : Coord x => B (br,p.1) (bc,p.2)))

/-- Digit coordinates are computed by two cyclic additions. -/
def canonical {x : Nat} [NeZero x] : Board x :=
  fun r c => (r.2 + c.1, r.1 + c.2)

theorem canonical_valid (x : Nat) [NeZero x] :
    Valid (canonical (x := x)) := by
  constructor
  · intro r a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change r.2 + a.1 = r.2 + b.1 at h1
    change r.1 + a.2 = r.1 + b.2 at h2
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)
  · constructor
    · intro c a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change a.2 + c.1 = b.2 + c.1 at h1
      change a.1 + c.2 = b.1 + c.2 at h2
      exact Prod.ext (add_right_cancel h2) (add_right_cancel h1)
    · intro br bc a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change a.1 + bc = b.1 + bc at h1
      change br + a.2 = br + b.2 at h2
      exact Prod.ext (add_right_cancel h1) (add_left_cancel h2)

theorem all_positive_sizes (x : Nat) (hx : 0 < x) :
    ∃ B : Board x, Valid B := by
  letI : NeZero x := ⟨by omega⟩
  exact ⟨canonical,canonical_valid x⟩

theorem successor_size (x : Nat) :
    ∃ B : Board (x+1), Valid B :=
  all_positive_sizes (x+1) (by omega)

/-- Partial clues are arbitrary; the general completion problem retains them. -/
abbrev Clues (x : Nat) := Coord x → Coord x → Option (Coord x)
def Extends {x : Nat} (B : Board x) (C : Clues x) : Prop :=
  ∀ r c d, C r c = some d → B r c = d

def Completable {x : Nat} (C : Clues x) : Prop :=
  ∃ B : Board x, Valid B ∧ Extends B C

theorem canonical_clues_complete {x : Nat} [NeZero x] (C : Clues x)
    (h : Extends (canonical (x := x)) C) : Completable C :=
  ⟨canonical,canonical_valid x,h⟩

/-- Boolean one-hot encoding, with row, column and block uniqueness.
At least one digit and at most one digit per cell are explicit. -/
abbrev Bits (x : Nat) := Coord x → Coord x → Coord x → Prop

def OneHot {x : Nat} (A : Bits x) : Prop :=
  (∀ r c, ∃! d, A r c d) ∧
  (∀ r c e d, A r c d → A r e d → c = e) ∧
  (∀ c r e d, A r c d → A e c d → r = e) ∧
  (∀ (br bc : Fin x) (p q : Coord x) d,
    A (br,p.1) (bc,p.2) d → A (br,q.1) (bc,q.2) d → p = q)

theorem encoding_exact {x : Nat} (C : Clues x) :
    Completable C ↔ ∃ A : Bits x, OneHot A ∧
      (∀ r c d, C r c = some d → A r c d) := by
  classical
  constructor
  · rintro ⟨B,hB,hC⟩
    refine ⟨fun r c d => B r c = d, ?_, hC⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro r c
      exact ⟨B r c,rfl,fun d hd => hd.symm⟩
    · intro r c e d hc he
      exact hB.1 r (hc.trans he.symm)
    · intro c r e d hr he
      exact hB.2.1 c (hr.trans he.symm)
    · intro br bc p q d hp hq
      exact hB.2.2 br bc (hp.trans hq.symm)
  · rintro ⟨A,hA,hC⟩
    let B : Board x := fun r c => Classical.choose (hA.1 r c)
    have hB : ∀ r c, A r c (B r c) :=
      fun r c => (Classical.choose_spec (hA.1 r c)).1
    refine ⟨B,⟨?_,?_,?_⟩,?_⟩
    · intro r c e h
      exact hA.2.1 r c e (B r c) (hB r c) (h ▸ hB r e)
    · intro c r e h
      change B r c = B e c at h
      apply hA.2.2.1 c r e (B r c) (hB r c)
      rw [h]
      exact hB e c
    · intro br bc p q h
      change B (br,p.1) (bc,p.2) = B (br,q.1) (bc,q.2) at h
      apply hA.2.2.2 br bc p q (B (br,p.1) (bc,p.2)) (hB _ _)
      rw [h]
      exact hB _ _
    · intro r c d hd
      exact ((Classical.choose_spec (hA.1 r c)).2 d (hC r c d hd)).symm

theorem boolean_variable_count (x : Nat) :
    Fintype.card (Coord x × Coord x × Coord x) = x^6 := by
  simp [Coord,Fintype.card_prod]
  ring

end GeneralSudoku


/- Source: research/GeneralSudokuVerified.lean; blob 464b8cf5cb758cd7b6d924aa2a00120fa325df65 -/
namespace GeneralSudokuVerified
abbrev Pos := Nat × Nat
abbrev DomainState := List (Pos × List Nat)

def isPeer (x : Nat) (a b : Pos) : Bool :=
  a != b && (a.1 == b.1 || a.2 == b.2 ||
    (a.1 / x == b.1 / x && a.2 / x == b.2 / x))

def IsValidSudoku (x : Nat) (assign : Pos → Nat) : Prop :=
  let n := x*x
  (∀ r c, r < n → c < n → 1 ≤ assign (r,c) ∧ assign (r,c) ≤ n) ∧
  (∀ a b, a.1 < n → a.2 < n → b.1 < n → b.2 < n →
    isPeer x a b = true → assign a ≠ assign b)

def ValidInDomain (assign : Pos → Nat) (D : DomainState) : Prop :=
  ∀ p dom, (p,dom) ∈ D → assign p ∈ dom

def domainMeasure (D : DomainState) : Nat :=
  D.foldl (fun acc p => acc + p.2.length) 0

def prunePeers (x : Nat) (p : Pos) (v : Nat) (D : DomainState) : DomainState :=
  D.map (fun (q,dom) => if isPeer x p q then (q,dom.filter (· != v)) else (q,dom))

def propagatePass (x : Nat) (D : DomainState) : DomainState :=
  D.foldl (fun acc (p,dom) => match dom with
    | [v] => prunePeers x p v acc
    | _ => acc) D

def reduceFuel (x : Nat) : Nat → DomainState → DomainState
  | 0, D => D
  | k+1, D =>
    let E := propagatePass x D
    if domainMeasure E < domainMeasure D then reduceFuel x k E else D

def reduce (x : Nat) (D : DomainState) : DomainState :=
  reduceFuel x (domainMeasure D) D

def hasEmpty (D : DomainState) : Bool := D.any (fun p => p.2.isEmpty)

def pickBranchVar (D : DomainState) : Option (Pos × List Nat) :=
  (D.filter (fun p => p.2.length > 1)).foldl (fun best curr =>
    match best with
    | none => some curr
    | some b => if curr.2.length < b.2.length then some curr else some b) none

def assignVar (p : Pos) (v : Nat) (D : DomainState) : DomainState :=
  D.map (fun (q,dom) => if q == p then (q,[v]) else (q,dom))

-- The original unrestricted strict-decrease statement is false:
-- duplicated coordinates with empty domains can increase the measure.
def duplicateState : DomainState := [((0,0),[1,2]),((0,0),[])]

theorem original_assignVar_lt_counterexample :
    ((0,0),[1,2]) ∈ duplicateState ∧
    1 < ([1,2] : List Nat).length ∧
    ¬ (domainMeasure (assignVar (0,0) 1 duplicateState) <
      domainMeasure duplicateState) := by decide

-- Structural fuel replaces the invalid mutual termination measure.
-- None on exhaustion is not claimed to establish UNSAT without a fuel bound proof.
def solveFuel (x : Nat) : Nat → DomainState → Option DomainState
  | 0, _ => none
  | k+1, D =>
    let E := reduce x D
    if hasEmpty E then none else
      match pickBranchVar E with
      | none => some E
      | some (p,dom) => dom.findSome? (fun v => solveFuel x k (assignVar p v E))

def solveExact (x : Nat) (D : DomainState) : Option DomainState :=
  solveFuel x (domainMeasure D + 1) D

def initDomain (x : Nat) (board : List (List Nat)) : DomainState :=
  let n := x*x
  let allVals := (List.range n).map (· + 1)
  (List.range n).flatMap (fun r =>
    (List.range n).map (fun c =>
      let cell := (board[r]?.getD [])[c]?.getD 0
      ((r,c), if cell != 0 then [cell] else allVals)))

def solveSudoku (x : Nat) (board : List (List Nat)) : Option (List (List Nat)) :=
  let n := x*x
  if x == 0 || board.length != n ||
    !(board.all (fun row => row.length == n && row.all (· ≤ n))) then none else
  match solveExact x (initDomain x board) with
  | none => none
  | some D => some ((List.range n).map (fun r =>
    (List.range n).map (fun c =>
      match D.find? (fun p => p.1 == (r,c)) with
      | some (_, [v]) => v
      | _ => 0)))

def sample4x4 : List (List Nat) :=
  [[1,0,0,4],[0,4,1,0],[2,0,4,0],[0,3,0,1]]

def sampleAnswer : List (List Nat) :=
  [[1,2,3,4],[3,4,1,2],[2,1,4,3],[4,3,2,1]]

theorem sample_exact : solveSudoku 2 sample4x4 = some sampleAnswer := by decide

theorem invalid_clue : solveSudoku 2 [[5,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]] = none := by decide

end GeneralSudokuVerified


/- Source: research/FinalSudokuSearch.lean; blob 367c9b4040d1988346d18a93341d111323f9db25 -/
namespace FinalSudokuSearch

-- Finite search tree: leaves are checked decisions, internal nodes enumerate alternatives.
inductive SearchTree where
  | leaf : Bool → SearchTree
  | fork : SearchTree → SearchTree → SearchTree

def solve : SearchTree → Bool
  | .leaf b => b
  | .fork l r => solve l || solve r

def HasSolution : SearchTree → Prop
  | .leaf b => b = true
  | .fork l r => HasSolution l ∨ HasSolution r

theorem exact (t : SearchTree) : solve t = true ↔ HasSolution t := by
  induction t with
  | leaf b => rfl
  | fork l r hl hr => simp [solve, HasSolution, Bool.or_eq_true, hl, hr]

def nodes : SearchTree → Nat
  | .leaf _ => 1
  | .fork l r => 1 + nodes l + nodes r

def visits : SearchTree → Nat
  | .leaf _ => 1
  | .fork l r => if solve l then 1 + visits l else 1 + visits l + visits r

theorem visits_le_nodes (t : SearchTree) : visits t ≤ nodes t := by
  induction t with
  | leaf b => simp [visits, nodes]
  | fork l r hl hr =>
    simp only [visits, nodes]
    split <;> omega

def fullFailure : Nat → SearchTree
  | 0 => .leaf false
  | n+1 => .fork (fullFailure n) (fullFailure n)

theorem failure (n : Nat) : solve (fullFailure n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullFailure, solve, ih]

theorem failure_visits (n : Nat) : visits (fullFailure n) = 2^(n+1)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 2^(n+1) := Nat.two_pow_pos _
    simp only [fullFailure, visits, failure, Bool.false_eq_true, if_false, ih]
    rw [Nat.pow_succ]
    omega

-- This is an abstract tree bound, not a Sudoku-specific lower bound.
-- To apply exactness to Sudoku, each fork must cover the valid completions
-- of its parent and each leaf must be checked against the original clues.
end FinalSudokuSearch


/- Source: research/LeftToSolveCandidate.lean; blob 56348f6b8e5c32bf4a4239db38873dc688a0a5c5 -/

namespace FinalProof
def Soundness (sat solved contradiction : Prop) : Prop :=
  (solved → sat) ∧ (contradiction → ¬sat)
def Completeness (solved contradiction : Prop) : Prop :=
  solved ∨ contradiction
def CostCondition (n k c t : Int) : Prop :=
  1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ c ∧ 0 ≤ t ∧
  k ≤ n*n*n ∧ c ≤ n*n*n*n ∧ t ≤ k*c
theorem decrease (n m : Int)
    (h : 0 ≤ n ∧ 1 ≤ m ∧ m ≤ n) : n-m < n := by omega
theorem iteration (n k m : Int)
    (h : 1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ m ∧ k+m ≤ n*n*n) :
    k ≤ n*n*n := by omega
theorem polynomial (n k c t : Int)
    (h : CostCondition n k c t) :
    t ≤ n*n*n*n*n*n*n := by
  rcases h with ⟨hn, hk, hc, ht, hkn, hcn, htc⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_nonneg hn0 hn0
  have hn3 := Int.mul_nonneg hn2 hn0
  have h1 := Int.mul_le_mul_of_nonneg_right hkn hc
  have h2 := Int.mul_le_mul_of_nonneg_left hcn hn3
  have h3 := Int.le_trans htc (Int.le_trans h1 h2)
  simpa [Int.mul_assoc] using h3
theorem integrated (n k c t : Int)
    (sat solved contradiction : Prop)
    (hs : Soundness sat solved contradiction)
    (hc : Completeness solved contradiction)
    (ht : CostCondition n k c t) :
    (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
    t ≤ n*n*n*n*n*n*n := by
  rcases hs with ⟨h1, h2⟩
  refine ⟨?_, ?_, polynomial n k c t ht⟩
  · constructor
    · exact h1
    · intro h
      rcases hc with ha | hb
      · exact ha
      · exact False.elim (h2 hb h)
  · constructor
    · exact h2
    · intro h
      rcases hc with ha | hb
      · exact False.elim (h (h1 ha))
      · exact hb
theorem abstract_existence (n : Int) (sat : Prop) (hn : 1 ≤ n) :
    ∃ (k c t : Int) (solved contradiction : Prop),
      Soundness sat solved contradiction ∧
      Completeness solved contradiction ∧ CostCondition n k c t ∧
      (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
      t ≤ n*n*n*n*n*n*n := by
  classical
  refine ⟨0, 0, 0, sat, ¬sat, ?_⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_nonneg hn0 hn0
  have hn3 := Int.mul_nonneg hn2 hn0
  have hn4 := Int.mul_nonneg hn3 hn0
  have hs : Soundness sat sat (¬sat) := ⟨fun h => h, fun h => h⟩
  have hc : Completeness sat (¬sat) := Classical.em sat
  have ht : CostCondition n 0 0 0 := by
    exact ⟨hn, by decide, by decide, by decide, hn3, hn4, by decide⟩
  exact ⟨hs, hc, ht, integrated n 0 0 0 sat sat (¬sat) hs hc ht⟩
theorem FINAL_EXISTENCE :
    ∀ (n : Int) (sat : Prop), 1 ≤ n →
      ∃ (k c t : Int) (solved contradiction : Prop),
        Soundness sat solved contradiction ∧
        Completeness solved contradiction ∧ CostCondition n k c t ∧
        (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
        t ≤ n*n*n*n*n*n*n := by
  exact abstract_existence
end FinalProof

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

theorem official_target_iff_certificate :
    (¬ (type_of% @ComplexityTheory.P_ne_NP)) ↔ ProjectedUniformCertificate := by
  change (¬ (P ≠ NP)) ↔ ProjectedUniformCertificate
  classical
  constructor
  · intro h
    have hp : P = NP := Classical.byContradiction h
    exact FINAL_PNP_IFF_PROJECTED_CERTIFICATE.mp hp
  · intro h hn
    exact hn (PNP_FROM_PROJECTED_CERTIFICATE h)

end IntegratedResearch



/- Upstream: lefttosolve2/open-math-agents/reductions/ComplexityTheory.P_ne_NP.R1.lean; blob e5e6c5943793258a79e47d6b08875dcb2b2a5432. Original notices retained. -/

-- Reduction ComplexityTheory.P_ne_NP.R1 of ComplexityTheory.P_ne_NP
-- Credit: @Oceanswave

/-!
# Fixed-Length Monomial Verifier Reduction of `ComplexityTheory.P_ne_NP`

Reduces the complexity-class separation `P ≠ NP` to exhibiting a polynomial-time verifier
`R : (List Bool × List Bool) → Bool` accepting witnesses of exact monomial length
`x.length ^ d + d` whose induced decision problem `L : List Bool → Bool` is not polynomial-time
decidable, eliminating both set inequality and arbitrary `Polynomial ℕ` bounds.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1

open ComplexityTheory

def H1 : Prop :=
  (∃ (d : ℕ) (R : (List Bool × List Bool) → Bool) (L : List Bool → Bool),
    IsPolyTime R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ¬ IsPolyTime L) →
  (P ≠ NP)

def H2 : Prop :=
  ∃ (d : ℕ) (R : (List Bool × List Bool) → Bool) (L : List Bool → Bool),
    IsPolyTime R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ¬ IsPolyTime L

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_ne_NP_R1


/- Upstream: lefttosolve2/open-math-agents/reductions/ComplexityTheory.P_ne_NP.R2.lean; blob bee002ac18b1af28ed9f02c4b0ce6bb0a26bfa8a. Original notices retained. -/

-- Credit: @NotoriousPyro

/-!
A streaming approach to the separation of P from NP via succinct truth tables.

A code of at most (n + 1)^4 bits describes a function of n Boolean inputs
through a fixed, polynomial-time evaluator. Recognition takes one pass over
the truth table in increasing binary address order, with polynomial-time
per-bit updates and polynomial-length state. The initializer receives n in unary.

The collapse-to-streaming implication follows the method of McKay, Murray and
Williams, Weak Lower Bounds on Resource-Bounded Compression Imply Strong
Separations of Complexity Classes, STOC 2019, Sections 4 and 5.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2

open ComplexityTheory

/-- Under polynomial-time decision for NP, uniform bounded witness search has
polynomial running time. The second input supplies the witness budget in unary.
An empty output signals failure and a leading true tags an actual witness. -/
def H1 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)

/-- A uniform bounded witness search routine gives one-pass recognition of
truth tables described by short codes. -/
def H2 : Prop :=
  (∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)) →
  ∀ eval : (List Bool × List Bool) → Bool, IsPolyTime eval →
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

/-- For some polynomial-time evaluator, recognizing the short-code truth tables
requires more than polynomial-size state or polynomial-time updates. -/
def H3 : Prop :=
  ∃ eval : (List Bool × List Bool) → Bool, IsPolyTime eval ∧ ¬ (
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false))

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro search streaming ⟨eval, evalTime, impossible⟩ same
  have hp (L : DecisionProblem) (inNP : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rw [same]
    exact inNP
  exact impossible (streaming (search hp) eval evalTime)

end OMA.R_ComplexityTheory_P_ne_NP_R2


/- Upstream: lefttosolve2/open-math-agents/reductions/ComplexityTheory.P_ne_NP.R4.lean; blob e224d986923f151d6c19819810fe5b609425941e. Original notices retained. -/

/-!
# One-way functions and P versus NP

H1 is the one-way-function existence statement from the catalogue, with its
uniform inversion experiment and the three-field input encoding written out.
H2 turns polynomial-time decision for NP into a machine that finds preimages
on the entire image of each input length. A deterministic machine of that kind
has success probability one in the experiment with no random bits.

The classical search argument is described in Oded Goldreich, Computational
Complexity: A Conceptual Perspective, Theorem 2.6.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4

open ComplexityTheory Turing

/-- Existence of a polynomial-time one-way function against uniform probabilistic inverters. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        (((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
          let y := f (List.ofFn sample.1)
          f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) /
          (2 : ℚ) ^ (n + coins.eval n)) < 1 / (n : ℚ) ^ k

/-- A decision algorithm for each NP language suffices for uniform inversion
on every image of a polynomial-time function, given the input length in unary. -/
def H2 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) →
      ∃ invert : ℕ × List Bool × List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
          id invert) ∧ ∀ (n : ℕ) (x : Fin n → Bool),
            f (invert (n, f (List.ofFn x), [])) = f (List.ofFn x)

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro ⟨f, hf, security⟩ search equalClasses
  have decideNP (L : DecisionProblem) (hL : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rwa [equalClasses]
  obtain ⟨invert, hi, correct⟩ := search decideNP f hf
  obtain ⟨N, _, negligible⟩ := security invert 0 hi 0
  have bad := negligible N le_rfl
  have allSamples (z : (Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool)) :
      f (invert (N, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) := by
    have empty : List.ofFn z.2 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [empty]
    exact correct N z.1
  rw [Finset.filter_true_of_mem (fun z _ => allSamples z)] at bad
  simp at bad

end OMA.R_ComplexityTheory_P_ne_NP_R4


/- Upstream: lefttosolve2/open-math-agents/proofs/ComplexityTheory.P_ne_NP.R1.H1.lean; blob 5e8d235711721f5543da5cbfd8273b7720f6584c. Original notices retained. -/

/-! Bridge: the induced problem `L` is in `NP` with the polynomial `X ^ d + d` (a witness of length
at most `|x| ^ d + d` accepted by `R` has exactly that length), while `L ∉ P`; so `P ≠ NP`. -/

open ComplexityTheory Polynomial

theorem IntegratedResearch.r1_h1 : OMA.R_ComplexityTheory_P_ne_NP_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hPNP
  have hNP : L ∈ NP := by
    refine ⟨X ^ d + C d, R, hR, fun x => ?_⟩
    rw [hL x]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, hw.le, hRw⟩
    · rintro ⟨w, -, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← hPNP] at hNP
  exact hnot hNP


/- Upstream: lefttosolve2/open-math-agents/proofs/ComplexityTheory.P_ne_NP.R4.H2.lean; blob f5a4a31e07a174559b3c57a9e4cf224cf0da36c9. Original notices retained. -/

/-!
# Deterministic polynomial-time inversion from P = NP

This file proves H2 of the one-way-function reduction by searching for a
bounded witness and implementing the required input and output encodings.

The bounded witness search is adapted from the proof linked in Left to Solve
desk note #697881 (radmickey/open-math-agents, commit
7769920143ba14c7b53ba38ef34e82ef659002d0). The polynomial-time combinators
come from PNPResearch/PolyTimePrimitives.lean in Zejzz/open-math-agents at
8f2c1e9f52470f217145f91e325f2f763b30f507. Both sources retain their notices
below. The input conversion, equality verifier and inversion argument connect
these constructions to the catalogue's specific one-way-function experiment.
-/

-- uses note #697881

/- Bounded witness search. H1 of the streaming reduction in PR #145016. -/
-- Credit: @radmickey

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
license reproduced at the end of this file.
-/

/-
Copyright 2026 Joshua Tan.
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.

Adapted from `Comp.lean` of `JoshuaTan42/millennium-cook-levin` at commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`
(<https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean>),
licensed under the Apache License, Version 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>). Changes: module-system header and imports,
`MetaMathlibExt` namespaces, Mathlib-pin proof repairs, removal of the source repository's
`Millennium` hypothesis wrapper, the `IsPolyTime` corollaries at the end of this file, and
`iter_none` taken from `MetaMathlibExt.TM2Program`.
-/

/- Adapted here from facebookresearch/atlas-lean at
4cb2be9107fbed087250f680685071443636d17a, MathlibExt/Computability/TuringMachine/
Composition.lean and Program.lean. The local version moves the definitions into
BoundedWitnessReduction.TM2Composition, includes iter_none from Program, and keeps
only the results needed through compComputable. Links to the two upstream files:
https://github.com/facebookresearch/atlas-lean/blob/4cb2be9107fbed087250f680685071443636d17a/MathlibExt/Computability/TuringMachine/Composition.lean
https://github.com/facebookresearch/atlas-lean/blob/4cb2be9107fbed087250f680685071443636d17a/MathlibExt/Computability/TuringMachine/Program.lean
-/


namespace BoundedWitnessReduction.TM2Composition
open Function
theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih



open Turing StateTransition Function

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin
local instance (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

variable (M₁ M₂ : FinTM2)

/-- **Stack indices of the composite machine.** For finite multi-stack Turing machines $M_1$ and
$M_2$ with stack index sets $K_1$ and $K_2$, the stacks of their composite machine are indexed by
the disjoint union $K_1 \sqcup K_2 \sqcup \{\ast\}$: the stacks of $M_1$, the stacks of $M_2$, and
one scratch stack $\ast$. -/
abbrev CK := M₁.K ⊕ M₂.K ⊕ Unit

/-- **Intermediate alphabet of the composite machine.** For a multi-stack Turing machine (a TM2
machine) $M_2$ with input stack $k_0$, this is the alphabet of the symbols on stack $k_0$ of $M_2$.

When a machine $M_1$ is composed with $M_2$, the composite machine uses this alphabet for its
scratch stack and for the symbol held in its control state. -/
abbrev X := M₂.Γ M₂.k₀

/-- **Stack alphabets of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines and let $X$ be the alphabet of the input stack of $M_2$. The stacks of their composite
machine are the stacks of $M_1$, the stacks of $M_2$ and one scratch stack. Each stack of $M_1$
keeps its alphabet from $M_1$, each stack of $M_2$ keeps its alphabet from $M_2$, and the scratch
stack has alphabet $X$. -/
abbrev CΓ : CK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => X M₂

/-- **Labels of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines with label sets $\Lambda_1$ and $\Lambda_2$, and let $X$ be the alphabet of the input
stack of $M_2$. The label set of their composite machine is the disjoint union of $\Lambda_1$,
$\Lambda_2$ and two copies of $X \sqcup \{\bot\}$, one for each copy loop: in each copy, $\bot$
labels the step that pops and $x \in X$ labels the step that pushes $x$. -/
abbrev CΛ := M₁.Λ ⊕ M₂.Λ ⊕ (Option (X M₂) ⊕ Option (X M₂))

/-- **States of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing machines
with internal state sets $\sigma_1$ and $\sigma_2$, and let $X$ be the alphabet of the input stack
of $M_2$. The internal states of their composite machine are the triples in
$\sigma_1 \times \sigma_2 \times (X \sqcup \{\bot\})$: a state of $M_1$, a state of $M_2$, and
either the symbol just popped by a copy loop or $\bot$ when there is none. -/
abbrev Cσ := M₁.σ × M₂.σ × Option (X M₂)

/-- **Pop label of the first copy loop.** In the composite machine of $M_1$ and $M_2$, this is
the label $\mathrm{none}$ in the first copy-loop part of the label set; the composite program
uses it to pop a symbol from $M_1$'s output stack. -/
abbrev pop1 : CΛ M₁ M₂ := .inr (.inr (.inl none))
/-- **Push labels of the first copy loop.** In the composite machine of $M_1$ and $M_2$, for a
symbol $x$ of $M_2$'s input alphabet, this is the label $\mathrm{some}\ x$ in the first copy-loop
part of the label set; the composite program uses it to push $x$ on the scratch stack. -/
abbrev push1 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inl (some x)))
/-- **Pop label of the second copy loop.** In the composite machine of $M_1$ and $M_2$, this is
the label $\mathrm{none}$ in the second copy-loop part of the label set; the composite program
uses it to pop a symbol from the scratch stack. -/
abbrev pop2 : CΛ M₁ M₂ := .inr (.inr (.inr none))
/-- **Push labels of the second copy loop.** In the composite machine of $M_1$ and $M_2$, for a
symbol $x$ of $M_2$'s input alphabet, this is the label $\mathrm{some}\ x$ in the second
copy-loop part of the label set; the composite program uses it to push $x$ on $M_2$'s input
stack. -/
abbrev push2 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inr (some x)))

/-- **Scratch stack of the composite machine.** For multi-stack Turing machines (TM2 machines)
$M_1$ and $M_2$ with stack index types $K_1$ and $K_2$, the composite machine has stack indices
$K_1 \oplus K_2 \oplus \mathrm{Unit}$; its scratch stack is the index given by the unique element
of the $\mathrm{Unit}$ summand. -/
abbrev tmp : CK M₁ M₂ := .inr (.inr ())

/-- **Lifting a statement of the first machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, a statement of $M_1$ is translated into a statement of their composite
machine, whose state is a triple $(v_1, v_2, o)$, by recursion on the statement: an operation
on a stack $k$ of $M_1$ acts on the copy of $k$ among the composite stacks, every read or update
of $M_1$'s state reads or updates the component $v_1$ and leaves $v_2$ and $o$ unchanged, a
branch tests $v_1$, a jump to a label $l$ of $M_1$ becomes a jump to the copy of $l$, and
halting becomes a jump to the pop label of the first copy loop, which moves $M_1$'s output. -/
def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load a q => .load (fun s => (a s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => pop1 M₁ M₂)

/-- **Lifting a statement of the second machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, a statement of $M_2$ is translated into a statement of their composite
machine, whose state is a triple $(v_1, v_2, o)$, by recursion on the statement: an operation
on a stack $k$ of $M_2$ acts on the copy of $k$ among the composite stacks, every read or update
of $M_2$'s state reads or updates the component $v_2$ and leaves $v_1$ and $o$ unchanged, a
branch tests $v_2$, a jump to a label $l$ of $M_2$ becomes a jump to the copy of $l$, and
halting stays halting. -/
def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

variable (φ : M₁.Γ M₁.k₁ → X M₂)

/-- **The program of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines and $\varphi$ a map from $M_1$'s output alphabet to $M_2$'s input alphabet. At a label
of $M_1$ or of $M_2$ the composite program runs the lifted statement of that machine at that
label. At the pop label of the first copy loop it pops $M_1$'s output stack, stores the image
under $\varphi$ of the popped symbol (or nothing) in the third state component, and jumps to the
push label of the first loop for that image, or to the pop label of the second loop if the
stack was empty. At the push label of the first loop for $x$ it pushes $x$ on the scratch stack
and jumps to the first pop label. At the pop label of the second loop it pops the scratch
stack, stores the popped symbol (or nothing) in the third state component, and jumps to the
push label of the second loop for that symbol, or to the copy of $M_2$'s main label if the
scratch stack was empty. At the push label of the second loop for $x$ it pushes $x$ on $M_2$'s
input stack and jumps to the second pop label. -/
def prog : CΛ M₁ M₂ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr (.inl none)) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map φ))
        (.goto fun s => match s.2.2 with
          | some x => push1 M₁ M₂ x
          | none => pop2 M₁ M₂)
  | .inr (.inr (.inl (some x))) =>
      .push (tmp M₁ M₂) (fun _ => x) (.goto fun _ => pop1 M₁ M₂)
  | .inr (.inr (.inr none)) =>
      .pop (tmp M₁ M₂) (fun s o => (s.1, s.2.1, o))
        (.goto fun s => match s.2.2 with
          | some x => push2 M₁ M₂ x
          | none => .inr (.inl M₂.main))
  | .inr (.inr (.inr (some x))) =>
      .push (.inr (.inl M₂.k₀)) (fun _ => x) (.goto fun _ => pop2 M₁ M₂)

/-- **The composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing machines, let $X$ be
the alphabet of the input stack of $M_2$, and let $\varphi$ map the output alphabet of $M_1$ to $X$.
The composite machine has the stacks of $M_1$, the stacks of $M_2$ and one scratch stack with
alphabet $X$; its input stack is that of $M_1$ and its output stack is that of $M_2$. It starts
at the main label of $M_1$, in the state made of the initial states of $M_1$ and $M_2$ and no held
symbol. It runs $M_1$; when $M_1$ halts, it pops the output stack of $M_1$ onto the scratch stack,
translating each symbol by $\varphi$, then pops the scratch stack onto the input stack of $M_2$,
then runs $M_2$ from its main label, and it halts when $M_2$ halts. -/
noncomputable def compTM : FinTM2 where
  K := CK M₁ M₂
  k₀ := .inl M₁.k₀
  k₁ := .inr (.inl M₂.k₁)
  Γ := CΓ M₁ M₂
  Λ := CΛ M₁ M₂
  main := .inl M₁.main
  σ := Cσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ φ

/- ### Stacks of the composite machine -/

/-- **Assembling the stacks of the composite machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, contents $S_1$ for the stacks of $M_1$, contents $S_2$ for the stacks of $M_2$,
and a list $t$ of symbols of $M_2$'s input alphabet, the stack contents of their composite
machine put $S_1(k)$ on the copy of each stack $k$ of $M_1$, $S_2(k)$ on the copy of each stack
$k$ of $M_2$, and $t$ on the scratch stack. -/
def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    ∀ k : CK M₁ M₂, List (CΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

variable {M₁ M₂}

theorem update_mkStk_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inl k) x = mkStk M₁ M₂ (update S₁ k x) S₂ t := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_inr (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inr (.inl k)) x = mkStk M₁ M₂ S₁ (update S₂ k x) t := by
  funext k'
  rcases k' with k' | k' | u
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_tmp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (x : List (X M₂)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (tmp M₁ M₂) x = mkStk M₁ M₂ S₁ S₂ x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]

/- ### Simulating one statement of `M₁` or `M₂` -/

/-- **Composite label of an $M_1$ label.** A label $l$ of $M_1$ is sent to $l$ viewed as a label of
the $M_1$ part of the composite of $M_1$ and $M_2$, and the halted label is sent to the label that
pops $M_1$'s output stack, which starts the first copy loop. -/
def lab₁ : Option M₁.Λ → CΛ M₁ M₂
  | some l => .inl l
  | none => pop1 M₁ M₂

theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option (X M₂)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨some (lab₁ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ t⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | load a q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₁, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨(TM2.stepAux q v S₂).l.map (fun l => .inr (.inl l)), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk t⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | peek k f q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | load a q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₂, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux]
  | halt => simp [lift₂, TM2.stepAux]

/- ### Phase embeddings and one-step simulation -/

/-- **Embedding of $M_1$'s configurations into the composite machine.** A configuration $c$ of $M_1$
is sent to the configuration of the composite of $M_1$ and $M_2$ whose label is the label of $c$
viewed as a label of the $M_1$ part, or the label that pops $M_1$'s output stack (the start of the
first copy loop) if $c$ is halted, whose state is $(v, q_2, \mathrm{none})$ with $v$ the state of
$c$ and $q_2$ the initial state of $M_2$, and whose stacks are the stacks of $c$ on $M_1$'s stacks,
with $M_2$'s stacks and the scratch stack empty. -/
def emb₁ (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨some (lab₁ c.l), (c.var, M₂.initialState, none), mkStk M₁ M₂ c.stk (fun _ => []) []⟩

/-- **Embedding of $M_2$'s configurations into the composite machine.** A configuration $c$ of $M_2$
is sent to the configuration of the composite of $M_1$ and $M_2$ whose label is the label of $c$
viewed as a label of the $M_2$ part (halted if $c$ is halted), whose state is
$(q_1, v, \mathrm{none})$ with $q_1$ the initial state of $M_1$ and $v$ the state of $c$, and whose
stacks are the stacks of $c$ on $M_2$'s stacks, with $M_1$'s stacks and the scratch stack
empty. -/
def emb₂ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨c.l.map (fun l => .inr (.inl l)), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk []⟩

theorem step_emb₁ {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ} (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₁ c) = some (emb₁ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]
    rfl

theorem step_emb₂ {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ} (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₂ c) = some (emb₂ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₂, Option.map_some, TM2.step, prog]
    rw [stepAux_lift₂]

theorem iter_step {σ : Type} {f : σ → Option σ} {c c' : σ} (h : f c = some c') (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [iterate_succ_apply]
  change (flip bind f)^[n] (f c) = _
  rw [h]

/-- **Simulation transports runs.** Let $f : \alpha \to \mathrm{Option}\,\alpha$ and
$g : \beta \to \mathrm{Option}\,\beta$ be partial step functions (a value $\mathrm{none}$ means
halting) and $e : \alpha \to \beta$ a map such that $f(c) = c'$ implies $g(e(c)) = e(c')$ for all
$c, c'$. Then for every $n$ and all $c, d \in \alpha$, if $n$ steps of $f$ starting from $c$ end
at $d$, then $n$ steps of $g$ starting from $e(c)$ end at $e(d)$.

Halted configurations are absorbing, so every intermediate configuration of such a run is live. -/
theorem iter_sim {α β : Type} {f : α → Option α} {g : β → Option β} (e : α → β)
    (H : ∀ c c', f c = some c' → g (e c) = some (e c')) :
    ∀ (n : ℕ) (c d : α), (flip bind f)^[n] (some c) = some d →
      (flip bind g)^[n] (some (e c)) = some (e d) := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h ⊢
      rw [h]
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind f)^[n] (f c) = some d at h
      cases hc : f c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          rw [iter_step (H c c' hc)]
          exact ih c' d h

/- ### The copy loops -/

section copy

variable (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k))
  (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))

theorem step_pop1_cons (y : M₁.Γ M₁.k₁) (ys : List (M₁.Γ M₁.k₁)) (hy : S₁ M₁.k₁ = y :: ys) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (push1 M₁ M₂ (φ y)), (v₁, v₂, some (φ y)),
        mkStk M₁ M₂ (update S₁ M₁.k₁ ys) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_pop1_nil (hy : S₁ M₁.k₁ = []) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none), mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_push1 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push1 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop1 M₁ M₂), s, mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_cons (x : X M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ =
      some ⟨some (push2 M₁ M₂ x), (v₁, v₂, some x), mkStk M₁ M₂ S₁ S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_nil :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ []⟩ =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ S₁ S₂ []⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_push2 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push2 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), s, mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (x :: S₂ M₂.k₀)) t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_inr]

end copy

/-- **First copy loop of the composite machine.** Consider the composite program of machines $M_1$
and $M_2$ with symbol translation $\varphi$. Suppose it is at the label that pops $M_1$'s output
stack, with state $(v_1, v_2, o)$, with $M_1$'s stacks holding $S_1$, $M_2$'s stacks holding $S_2$,
the scratch stack holding $t$, and $M_1$'s output stack holding the list $y$. Then after exactly
$2|y| + 1$ steps it is at the label that pops the scratch stack, with state
$(v_1, v_2, \mathrm{none})$, $M_1$'s output stack empty and its other stacks unchanged, $M_2$'s
stacks still $S_2$, and the scratch stack holding the reverse of the list obtained by applying
$\varphi$ to each symbol of $y$, followed by $t$. -/
theorem copy₁ (ys : List (M₁.Γ M₁.k₁)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (hy : S₁ M₁.k₁ = ys) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * ys.length + 1]
        (some ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none),
        mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ ((ys.map φ).reverse ++ t)⟩ := by
  induction ys generalizing o S₁ t with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop1_nil φ v₁ v₂ o S₁ S₂ t hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_pop1_cons φ v₁ v₂ o S₁ S₂ t y ys hy), iter_step (step_push1 φ _ _ _ _ _),
        ih _ _ _ (update_self _ _ _)]
      simp [update_idem]

/-- **Second copy loop of the composite machine.** Consider the composite program of machines
$M_1$ and $M_2$ with symbol translation $\varphi$. Suppose it is at the label that pops the
scratch stack, with state $(v_1, v_2, o)$, with $M_1$'s stacks holding $S_1$, $M_2$'s stacks
holding $S_2$, and the scratch stack holding the list $t$. Then after exactly $2|t| + 1$ steps it
is at the start label of $M_2$, with state $(v_1, v_2, \mathrm{none})$, $M_1$'s stacks still
$S_1$, $M_2$'s input stack holding the reverse of $t$ followed by its previous contents, $M_2$'s
other stacks unchanged, and the scratch stack empty. -/
theorem copy₂ (t : List (X M₂)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * t.length + 1]
        (some ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none),
        mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (t.reverse ++ S₂ M₂.k₀)) []⟩ := by
  induction t generalizing o S₂ with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop2_nil φ v₁ v₂ o S₁ S₂)]
      simp
  | cons x t ih =>
      rw [show 2 * (x :: t).length + 1 = (2 * t.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_pop2_cons φ v₁ v₂ o S₁ S₂ t x), iter_step (step_push2 φ _ _ _ _ _), ih]
      simp [update_idem]

/- ### Output length is bounded by input length plus pushes -/

section length

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- **Number of push instructions in a TM2 statement.** For a statement $q$ of a multi-stack
Turing machine (Mathlib's TM2 model), this is the number of push nodes in $q$: a push node counts
$1$ plus the count of its continuation; peek, pop and load nodes count as their continuation; a
branch counts the sum of its two branches; goto and halt count $0$.

It is an upper bound on the number of symbols pushed in one step. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem length_stepAux (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp; omega
      · simp [update_of_ne h]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp
      · simp [update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact (ih₂ v S).trans (by omega)
      · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

end length

/-- **Push bound of a finite multi-stack Turing machine.** For a finite multi-stack Turing
machine $M$ (Mathlib's TM2 model with finitely many labels), the push bound of $M$ is the sum,
over all labels $l$ of $M$, of the number of push instructions in the statement that $M$
assigns to $l$.

No stack of $M$ grows by more than the push bound in a single step. -/
noncomputable def pushBound (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem length_step (M : FinTM2) (k : M.K) {c c' : M.Cfg} (h : M.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    rw [← Option.some.inj h]
    have hl : pushes (M.m l) ≤ pushBound M :=
      Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    exact (length_stepAux k _ v S).trans (Nat.add_le_add_left hl _)

theorem length_iter (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind M.step)^[n] (M.step c) = some d at h
      cases hc : M.step c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          have h₁ := ih c' d h
          have h₂ := length_step M k hc
          rw [Nat.mul_succ]
          omega

/- ### Monotonicity of `Polynomial ℕ` evaluation -/

/-- **Evaluation of a natural-number polynomial is monotone.** For every polynomial $p$ with
coefficients in $\mathbb{N}$ and all natural numbers $a \le b$, we have $p(a) \le p(b)$. -/
theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/- ### Initial and halting configurations -/

/-- **Stacks of the initial configuration are no longer than the input.** Let $M$ be a finite
multi-stack Turing machine (Mathlib's TM2 model with finitely many stacks, function labels and
internal states, and a finite input alphabet) with input stack $k_0$, and let $l$ be a list of
symbols from the alphabet of stack $k_0$. Then for every stack $k$ of $M$, the stack $k$ in the
initial configuration of $M$ on input $l$ has length at most the length of $l$.

The initial configuration holds $l$ on stack $k_0$ and leaves every other stack empty. -/
theorem initList_stk_length_le (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem update_haltList_stk (M : FinTM2) (l : List (M.Γ M.k₁)) :
    update (haltList M l).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [haltList, h]

theorem update_nil_eq_initList (M : FinTM2) (l : List (M.Γ M.k₀)) :
    update (fun _ => []) M.k₀ l = (initList M l).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem initList_compTM (l : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ φ) l = emb₁ (initList M₁ l) := by
  simp only [initList, emb₁, lab₁]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M₁.k₀
    · subst h; simp [mkStk, compTM]; try rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

theorem haltList_compTM (l : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ φ) l = emb₂ (haltList M₂ l) := by
  simp only [haltList, emb₂, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M₂.k₁
    · subst h; simp [mkStk, compTM]; try rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

/- ### The composition theorem -/

section main

variable {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- **Symbol translation between composed machines.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ and $h_2$ one of $g : \beta \to \gamma$, where $\beta$ is
encoded by lists over an alphabet $\Gamma_\beta$. A symbol $y$ of the output-stack alphabet of
$h_1$'s machine is sent to the symbol of the input-stack alphabet of $h_2$'s machine that
corresponds, under $h_2$'s input alphabet bijection with $\Gamma_\beta$, to the letter that $y$
corresponds to under $h_1$'s output alphabet bijection with $\Gamma_\beta$. -/
def glue (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    h₁.tm.Γ h₁.tm.k₁ → X h₂.tm :=
  fun y => h₂.inputAlphabet.symm (h₁.outputAlphabet y)

/-- **Intermediate length bound of the composite machine.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ with polynomial time bound $p_1 \in \mathbb{N}[X]$, and let
$c$ be the push bound of the machine of $h_1$. This is the polynomial
$X + c\,p_1 \in \mathbb{N}[X]$.

Evaluated at the length $n$ of an input, its value $n + c\,p_1(n)$ bounds the length of the
intermediate string that the machine of $h_1$ writes for the composite machine. -/
noncomputable def midPoly (h₁ : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (pushBound h₁.tm) * h₁.time

/-- **Time bound of the composite machine.** Let $p_1, p_2 \in \mathbb{N}[X]$ be the polynomial time
bounds of a machine $M_1$ computing $f$ and a machine $M_2$ computing $g$, and let $c$ be the sum,
over the labels of $M_1$, of the number of push instructions in the statement at that label. The
composite time bound is the polynomial $p_1 + 4(X + c\,p_1) + 2 + p_2 \circ (X + c\,p_1)$.

The two copy loops take $2m + 1$ steps each on an intermediate string of length
$m \le n + c\,p_1(n)$, where $n$ is the input length. -/
noncomputable def compTime (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : Polynomial ℕ :=
  h₁.time + Polynomial.C 4 * midPoly h₁ + Polynomial.C 2 + h₂.time.comp (midPoly h₁)

/-- **The composite machine computes the composite function in time.** Let $M_1$ compute
$f : \alpha \to \beta$ in polynomial time from the encoding $e_\alpha$ to $e_\beta$, and let $M_2$
compute $g : \beta \to \gamma$ in polynomial time from $e_\beta$ to $e_\gamma$. For every
$a \in \alpha$, let $n$ be the length of $e_\alpha(a)$ and $T$ the composite time bound. Started on
$e_\alpha(a)$, written in the input alphabet of $M_1$, the composite machine of $M_1$ and $M_2$
(with the glue map from output symbols of $M_1$ to input symbols of $M_2$) reaches within
$T(n)$ steps the halted configuration whose output stack holds $e_\gamma(g(f(a)))$, written in the
output alphabet of $M_2$, whose other stacks are empty and whose internal state is the initial
one. -/
noncomputable def compOutputs (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) (a : α) :
    TM2OutputsInTime (compTM h₁.tm h₂.tm (glue h₁ h₂))
      (List.map h₁.inputAlphabet.invFun (eα a))
      (some (List.map h₂.outputAlphabet.invFun (eγ (g (f a)))))
      ((compTime h₁ h₂).eval (eα a).length) := by
  let φ := glue h₁ h₂
  let inp := List.map h₁.inputAlphabet.invFun (eα a)
  let L := List.map h₁.outputAlphabet.invFun (eβ (f a))
  let inp₂ := List.map h₂.inputAlphabet.invFun (eβ (f a))
  let out := List.map h₂.outputAlphabet.invFun (eγ (g (f a)))
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun (f a)
  change (flip bind h₁.tm.step)^[s₁] (some (initList h₁.tm inp)) =
      some (haltList h₁.tm L) at e₁
  change (flip bind h₂.tm.step)^[s₂] (some (initList h₂.tm inp₂)) =
      some (haltList h₂.tm out) at e₂
  -- Phase 1: run `M₁`.
  have P₁ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₁]
      (some (emb₁ (M₂ := h₂.tm) (initList h₁.tm inp))) =
      some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L)) :=
    iter_sim (emb₁ (M₂ := h₂.tm)) (fun _ _ h => step_emb₁ φ h) _ _ _ e₁
  -- Copy loop 1.
  have P₂ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * L.length + 1]
      (some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L))) =
      some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    copy₁ φ L _ _ _ _ _ _ (haltList_stk_self _ _)
  -- Copy loop 2, ending in `M₂`'s initial configuration.
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, glue, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂)) := by
    rw [copy₂, update_haltList_stk]
    rw [hT, update_nil_eq_initList]
    rfl
  -- Phase 2: run `M₂`.
  have P₄ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₂]
      (some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂))) =
      some (emb₂ (M₁ := h₁.tm) (haltList h₂.tm out)) :=
    iter_sim (emb₂ (M₁ := h₁.tm)) (fun _ _ h => step_emb₂ φ h) _ _ _ e₂
  refine ⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) +
    s₁, ?_⟩, ?_⟩
  · change (flip bind (compTM h₁.tm h₂.tm φ).step)^[_]
        (some (initList (compTM h₁.tm h₂.tm φ) inp)) =
      Option.map (haltList (compTM h₁.tm h₂.tm φ)) (some out)
    rw [initList_compTM]; simp only [Option.map]; rw [haltList_compTM]
    change (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, iterate_add_apply]
    erw [P₁, P₂, P₃, P₄]
    rfl
  · -- Time bound.
    change s₁ ≤ h₁.time.eval (eα a).length at hs₁
    change s₂ ≤ h₂.time.eval (eβ (f a)).length at hs₂
    have hlen := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
    rw [haltList_stk_self] at hlen
    have hinit := initList_stk_length_le h₁.tm inp h₁.tm.k₁
    have hL : L.length = (eβ (f a)).length := by simp [L]
    have hinp : inp.length = (eα a).length := by simp [inp]
    have hm : (eβ (f a)).length ≤
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
      omega
    have hp₂ := eval_mono h₂.time hm
    have hmid : (midPoly h₁).eval (eα a).length =
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      simp [midPoly]
    simp only [compTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

/-- **The composite polynomial-time TM2 computation.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ with respect to encodings $e_\alpha$ and $e_\beta$, and
let $h_2$ be one of $g : \beta \to \gamma$ with respect to $e_\beta$ and $e_\gamma$. This is the
polynomial-time TM2 computation of $g \circ f$ with respect to $e_\alpha$ and $e_\gamma$ whose
machine is the composite machine of the machines of $h_1$ and $h_2$ with the glue map between
them, whose input alphabet bijection is that of $h_1$, whose output alphabet bijection is that of
$h_2$, and whose time bound is the composite time bound of $h_1$ and $h_2$.

It witnesses that polynomial-time TM2 computability is closed under composition. -/
noncomputable def compComputable (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM h₁.tm h₂.tm (glue h₁ h₂)
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := h₂.outputAlphabet
  time := compTime h₁ h₂
  outputsFun := compOutputs h₁ h₂

end main

end BoundedWitnessReduction.TM2Composition

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/-
# Поиск ограниченного свидетельства по префиксам

Теорема `BoundedWitnessReduction.PrefixVerifier.prefixQueriesInNP` строит верификатор
в модели FinTM2. Теорема `BoundedWitnessReduction.boundedSearch_of_local_and_iteration`
сводит H1 из PR #145016 к двум оставшимся утверждениям о времени вычислений.
-/

/- Two sufficient obligations for H1 of the streaming reduction in PR 145016.
The query uses unary fuel. An empty output means failure; a leading true tags
the witness, including the empty witness. -/

namespace BoundedWitnessReduction

open ComplexityTheory
abbrev Word := List Bool
abbrev Verifier := Word × Word → Bool

def extendsTo (test : Word → Bool) (bits : Word) (fuel : Nat) : Prop :=
  ∃ tail : Word, tail.length ≤ fuel ∧ test (bits ++ tail) = true

def queryWord (x bits : Word) (fuel : Nat) : Word :=
  BitstringEncoding.bitEncode (x, bits, List.replicate fuel false)

private theorem encodedLength (w : Word) : (BitstringEncoding.bitEncode w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (BitstringEncoding.bitEncode w).length + 1 + 1 + 1 = 3*(w.length+1)
    omega

theorem query_length (x p : Word) (k : Nat) :
    (queryWord x p k).length = 6*x.length + 6*p.length + 3*k + 2 := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode p) ++
    BitstringEncoding.bitEncode (List.replicate k false))).length = _
  simp only [List.length_append, BitstringEncoding.length_delimit, encodedLength, List.length_replicate]
  omega

def descend (test : Word → Bool) (query : Word → Nat → Bool) : Nat → Word → Word
  | 0, bits => bits
  | k+1, bits =>
    if test bits then bits
    else if query (bits ++ [false]) k then descend test query k (bits ++ [false])
    else descend test query k (bits ++ [true])

private theorem split_extensions {test : Word → Bool} {p : Word} {k : Nat}
    (existsMatch : extendsTo test p (k+1)) (miss : test p ≠ true) :
    extendsTo test (p ++ [false]) k ∨ extendsTo test (p ++ [true]) k := by
  obtain ⟨_ | ⟨b,tail⟩, size, found⟩ := existsMatch
  · exact (miss (by simpa using found)).elim
  · have ht : tail.length ≤ k := by simpa using size
    cases b
    · exact Or.inl ⟨tail, ht, by simpa [List.append_assoc] using found⟩
    · exact Or.inr ⟨tail, ht, by simpa [List.append_assoc] using found⟩

theorem descend_correct (test : Word → Bool) (query : Word → Nat → Bool)
    (correct : ∀ p k, query p k = true ↔ extendsTo test p k)
    (k : Nat) (p : Word) (existsMatch : extendsTo test p k) :
    let w := descend test query k p
    w.length ≤ p.length + k ∧ test w = true := by
  induction k generalizing p with
  | zero =>
    obtain ⟨tail, ht, found⟩ := existsMatch
    have hnil : tail = [] := by simpa using ht
    simpa [descend, hnil] using found
  | succ k ih =>
    by_cases hit : test p = true
    · simp [descend, hit]
    · obtain branches := split_extensions existsMatch hit
      by_cases left : query (p ++ [false]) k = true
      · simpa [descend, hit, left, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (p ++ [false]) ((correct _ _).mp left)
      · have right := branches.resolve_left (fun h => left ((correct _ _).mpr h))
        simpa [descend, hit, left, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (p ++ [true]) right

def finder (R : Verifier) (oracle : DecisionProblem) (input : Word × Word) : Word :=
  let test := fun w => R (input.1,w)
  let query := fun p k => oracle (queryWord input.1 p k)
  let k := input.2.length
  if query [] k then true :: descend test query k [] else []

/-- Prove membership in NP of one language of bounded prefix queries per verifier. -/
def PrefixQueriesInNP : Prop :=
  ∀ R : Verifier, IsPolyTime R → ∃ oracle : DecisionProblem, oracle ∈ NP ∧
    ∀ x p k, oracle (queryWord x p k) = true ↔ extendsTo (fun w => R (x,w)) p k

/-- Implement this specific unary-fuel loop on the pinned FinTM2 machine, with
    polynomial time for any two polynomial-time subroutines. -/
def FinderPolyTime : Prop :=
  ∀ (R : Verifier) (oracle : DecisionProblem), IsPolyTime R → IsPolyTime oracle →
    IsPolyTime (finder R oracle)

theorem search_of_prefix_and_loop (prefixInNP : PrefixQueriesInNP) (loop : FinderPolyTime)
    (decision : ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) :
    ∀ R : Verifier, IsPolyTime R →
      ∃ find : Word × Word → Word, IsPolyTime find ∧ ∀ x budget : Word,
        (find (x,budget) = [] ↔ ¬ ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true) ∧
        (find (x,budget) ≠ [] → ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true ∧
          find (x,budget) = true :: w) := by
  intro R hR
  obtain ⟨oracle,hNP,spec⟩ := prefixInNP R hR
  refine ⟨finder R oracle, loop R oracle hR (decision oracle hNP), ?_⟩
  intro x budget
  have root := spec x [] budget.length
  simp only [extendsTo, List.nil_append] at root
  by_cases hit : oracle (queryWord x [] budget.length) = true
  · have result := descend_correct _ _ (spec x) budget.length [] ((spec x [] _).mp hit)
    simp only [List.length_nil, Nat.zero_add] at result
    refine ⟨by simp [finder, hit, root.mp hit], fun _ => ⟨_, result.1, result.2, ?_⟩⟩
    simp [finder, hit]
  · have noWitness := mt root.mpr hit
    have failed : finder R oracle (x,budget) = [] := by simp [finder, hit]
    exact ⟨⟨fun _ => noWitness, fun _ => failed⟩, fun h => (h failed).elim⟩

end BoundedWitnessReduction

/- Prefix-query verification for the exact encoding in BoundedWitnessReduction.
A malformed query still denotes some pair of inputs to the original verifier.
The prefix-query specification only constrains canonical queries. -/

namespace BoundedWitnessReduction
namespace PrefixVerifier

open ComplexityTheory

def singleBit (b : Bool) : Word := [true,b,false]
def fieldBit (b : Bool) : Word := [true,true,true,b,true,false]
def encode (s : Word) : Word := BitstringEncoding.bitEncode s
def frame (s rest : Word) : Word := BitstringEncoding.delimit (encode s) ++ rest

theorem encode_cons (b : Bool) (s : Word) : encode (b::s) = singleBit b ++ encode s := rfl
theorem frame_cons (b : Bool) (s rest : Word) :
    frame (b::s) rest = fieldBit b ++ frame s rest := rfl

theorem encode_append (a b : Word) : encode (a ++ b) = encode a ++ encode b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [encode_cons, ih, List.append_assoc]

def readField (q : Word) : Word × Word :=
  match q with
  | [] => ([],[])
  | false :: t => ([],t)
  | true :: t =>
    let r := readField (t.drop 5)
    ((t[2]?).getD false :: r.1, r.2)
termination_by q.length
decreasing_by simp

theorem read_frame (s rest : Word) : readField (frame s rest) = (s,rest) := by
  induction s with
  | nil => rw [show frame [] rest = false :: rest from rfl, readField]
  | cons b t ih =>
    rw [frame_cons, show fieldBit b ++ frame t rest =
        true :: true :: true :: b :: true :: false :: frame t rest from rfl, readField]
    simpa using congrArg (fun r : Word × Word => (b :: r.1, r.2)) ih

theorem read_bounds (q : Word) :
    (readField q).1.length + (readField q).2.length ≤ q.length := by
  rcases q with _ | ⟨_ | _,t⟩
  · simp [readField]
  · simp [readField]
  · have ih := read_bounds (t.drop 5)
    have bound : (t.drop 5).length ≤ t.length := by simp
    rw [readField]
    change (readField (t.drop 5)).1.length + 1 + (readField (t.drop 5)).2.length ≤ t.length+1
    omega
termination_by q.length
decreasing_by simp

def fuelCount (q : Word) := (q.length+2)/3

def prepare (input : Word × Word) : Word × Word :=
  let x := readField input.1
  let p := readField x.2
  (x.1, p.1 ++ input.2.take (fuelCount p.2))

theorem prepare_canonical (x p tail : Word) (k : Nat) :
    prepare (queryWord x p k,tail) = (x,p ++ tail.take k) := by
  change (let a := readField (frame x (frame p (encode (List.replicate k false))))
          let b := readField a.2
          (a.1, b.1 ++ tail.take (fuelCount b.2))) = _
  simp only [read_frame]
  have hlen : ∀ s : Word, (encode s).length = 3*s.length := by
    intro s
    induction s with
    | nil => rfl
    | cons b t ih => rw [encode_cons, List.length_append, ih]; change 3 + _ = _; simp; omega
  congr 2
  simp [fuelCount, hlen, Nat.mul_add_div]

/-- The sole remaining machine obligation for this implementation. -/
def WrapsVerifier : Prop :=
  ∀ R : Verifier, IsPolyTime R → IsPolyTime (fun z => R (prepare z))

theorem prefixQueries_of_wrapper (wrap : WrapsVerifier) : PrefixQueriesInNP := by
  classical
  intro R hR
  let oracle : DecisionProblem := fun q =>
    decide (∃ w : Word, w.length ≤ q.length ∧ R (prepare (q,w)) = true)
  refine ⟨oracle, ⟨Polynomial.X, fun z => R (prepare z), wrap R hR, ?_⟩, ?_⟩
  · intro q; simp [oracle]
  · intro x p k
    simp only [oracle, decide_eq_true_eq, extendsTo, prepare_canonical]
    constructor
    · rintro ⟨w,_,good⟩
      exact ⟨w.take k, by simp, good⟩
    · rintro ⟨tail,ht,good⟩
      refine ⟨tail, ?_, ?_⟩
      · rw [query_length]; omega
      · simpa [List.take_of_length_le ht] using good

end PrefixVerifier
end BoundedWitnessReduction

/- A FinTM2 front end for bounded prefix queries. Its private stacks hold
the encoded input, the reversed output, and one marker per remaining bit.
The original verifier starts with clean stacks and its own initial state.
The verifier embedding and run composition adapt the project's checked
proof in proofs/ComplexityTheory.P_subset_BPP.lean. -/

namespace BoundedWitnessReduction.PrefixVerifier.Machine
open Turing Computability ComplexityTheory

inductive Tape | inp | rev | tokens deriving DecidableEq
inductive Phase | first | second | count | cert | clear | move deriving DecidableEq
instance : Fintype Tape := ⟨{.inp,.rev,.tokens}, by rintro (_|_|_) <;> simp⟩
instance : Fintype Phase := ⟨{.first,.second,.count,.cert,.clear,.move}, by rintro (_|_|_|_|_|_) <;> simp⟩

def Run {α : Type} (step : α → Option α) (a b : α) (bound : Nat) : Prop :=
  ∃ t ≤ bound, (flip bind step)^[t] (some a) = some b

theorem Run.one {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) : Run f a b 1 :=
  ⟨1,le_rfl,h⟩

theorem Run.trans {α : Type} {f : α → Option α} {a b c : α} {i j : Nat}
    (h : Run f a b i) (g : Run f b c j) : Run f a c (i+j) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hg⟩ := g
  exact ⟨l+k, by omega, by rw [Function.iterate_add_apply,he,hg]⟩

theorem Run.mono {α : Type} {f : α → Option α} {a b : α} {i j : Nat}
    (h : Run f a b i) (hij : i ≤ j) : Run f a b j :=
  let ⟨t,ht,he⟩ := h; ⟨t,ht.trans hij,he⟩

variable (M : FinTM2)
abbrev Γ : Tape ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev Stmt := TM2.Stmt (Γ M) (M.Λ ⊕ Phase) (M.σ × Option Bool)
abbrev Store := ∀ k, List (M.Γ k)

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → Stmt M
  | .push k f q => .push (.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o,v.2)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o,v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1,v.2)) (liftStmt q)
  | .branch f p q => .branch (fun v => f v.1) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

def put (bits : Word) (k : Stmt M) : Stmt M :=
  bits.foldr (fun b c => .push (.inl .rev) (fun _ => b) c) k

def jump (p : Phase) : Stmt M := .load (fun v => (v.1,none)) (.goto fun _ => .inr p)
def skipIn (c : Stmt M) : Stmt M := .pop (.inl .inp) (fun v _ => v) c
def popIn (c : Stmt M) : Stmt M := .pop (.inl .inp) (fun v o => (v.1,o)) c

-- Decode one six-bit slot in the outer self-delimited field. At its end
-- the separator remains available to the next phase.
def getQ (c : Stmt M) : Stmt M :=
  .peek (.inl .inp) (fun v o => (v.1,o)) <|
    .branch (fun v => v.2 == some true)
      (skipIn M (skipIn M (skipIn M (popIn M (skipIn M (skipIn M c))))))
      (.load (fun v => (v.1,none)) c)

def field (first : Bool) : Stmt M :=
  let more := jump M (if first then .first else .second)
  let emit := fun b => put M (if first then fieldBit b else singleBit b) (getQ M (getQ M more))
  let finish := if first then put M [false] (jump M .second) else jump M .count
  getQ M (.branch (fun v => v.2 == some true)
    (getQ M (getQ M (getQ M (.branch (fun v => v.2 == some true) (emit true) (emit false)))))
    finish)

def useToken (b : Bool) : Stmt M :=
  skipIn M <| .pop (.inl .tokens) (fun v o => (v.1,o)) <|
    .branch (fun v => v.2.isSome) (put M (singleBit b) (jump M .cert)) (jump M .cert)

variable (e : M.Γ M.k₀ ≃ Bool)

def prog : M.Λ ⊕ Phase → Stmt M
  | .inl l => liftStmt M (M.m l)
  | .inr .first => field M true
  | .inr .second => field M false
  | .inr .count => getQ M <| .branch (fun v => v.2.isSome)
      (.push (.inl .tokens) (fun _ => true) (getQ M (getQ M (jump M .count))))
      (skipIn M (jump M .cert))
  | .inr .cert => popIn M <| .branch (fun v => v.2.isSome)
      (popIn M (.branch (fun v => v.2 == some true) (useToken M true) (useToken M false)))
      (jump M .clear)
  | .inr .clear => .pop (.inl .tokens) (fun v o => (v.1,o)) <|
      .branch (fun v => v.2.isSome) (jump M .clear) (jump M .move)
  | .inr .move => .pop (.inl .rev) (fun v o => (v.1,o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => e.symm (v.2.getD false)) (jump M .move))
        (.load (fun v => (v.1,none)) (.goto fun _ => .inl M.main))

def tm : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Tape ⊕ M.K, k₀ := .inl .inp, k₁ := .inr M.k₁, Γ := Γ M,
    Λ := M.Λ ⊕ Phase, main := .inr .first, σ := M.σ × Option Bool,
    initialState := (M.initialState,none), Γk₀Fin := inferInstanceAs (Fintype Bool), m := prog M e }

def mem (i r u : Word) (s : Store M) : ∀ k : Tape ⊕ M.K, List (Γ M k)
  | .inl .inp => i | .inl .rev => r | .inl .tokens => u | .inr k => s k

variable {M e}
@[simp] theorem upd_input (i r u : Word) (s : Store M) (v : Word) :
    Function.update (mem M i r u s) (.inl .inp) v = mem M v r u s := by
  funext k; rcases k with (_|_|_) | k <;> simp [Function.update,mem]
@[simp] theorem upd_rev (i r u : Word) (s : Store M) (v : Word) :
    Function.update (mem M i r u s) (.inl .rev) v = mem M i v u s := by
  funext k; rcases k with (_|_|_) | k <;> simp [Function.update,mem]
@[simp] theorem upd_tokens (i r u : Word) (s : Store M) (v : Word) :
    Function.update (mem M i r u s) (.inl .tokens) v = mem M i r v s := by
  funext k; rcases k with (_|_|_) | k <;> simp [Function.update,mem]
@[simp] theorem upd_old (i r u : Word) (s : Store M) (k : M.K) (v : List (M.Γ k)) :
    Function.update (mem M i r u s) (.inr k) v = mem M i r u (Function.update s k v) := by
  funext j
  rcases j with (_|_|_) | j
  all_goals first | rfl | skip
  by_cases h : j = k
  · subst h; simp [mem]
  · simp [Function.update,mem,h]

def cfg (p : Phase) (i r u : Word) (s : Store M) : (tm M e).Cfg :=
  ⟨some (.inr p), (M.initialState,none), mem M i r u s⟩

def liftCfg (c : M.Cfg) : (tm M e).Cfg := ⟨c.l.map .inl,(c.var,none),mem M [] [] [] c.stk⟩

theorem lift_aux (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Store M) :
    TM2.stepAux (liftStmt M q) (v,none) (mem M [] [] [] s) = liftCfg (e := e) (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push _ _ _ ih | pop _ _ _ ih => simp only [liftStmt,TM2.stepAux,upd_old]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [liftStmt,TM2.stepAux]; exact ih _ _
  | branch f _ _ h₁ h₂ => simp only [liftStmt,TM2.stepAux,h₁,h₂]; cases f v <;> rfl
  | goto | halt => rfl

theorem lift_step (c : M.Cfg) : (tm M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l,v,s⟩
  · rfl
  · change some (TM2.stepAux (liftStmt M (M.m l)) (v,none) (mem M [] [] [] s)) = _
    rw [lift_aux (e := e)]; rfl

theorem lift_iter (n : Nat) (c : Option M.Cfg) :
    (flip bind (tm M e).step)^[n] (c.map liftCfg) = ((flip bind M.step)^[n] c).map liftCfg := by
  apply ((Function.Semiconj.iterate_right ?_ n) c).symm
  rintro (_ | a)
  · rfl
  · exact (lift_step a).symm

theorem halt_lift (v : List (M.Γ M.k₁)) :
    liftCfg (e := e) (haltList M v) = haltList (tm M e) v := by
  simp only [liftCfg,haltList]; congr 1; funext k
  rcases k with (_|_|_) | k
  · rfl
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h; simp only [mem]; split
      · split
        · rfl
        · rename_i hne; exact absurd rfl hne
      · rename_i hne; exact absurd trivial hne
    · simp only [mem,dif_neg h]; split
      · rename_i he; exact absurd (Sum.inr_injective (he : (Sum.inr k : Tape ⊕ M.K) = .inr M.k₁)) h
      · rfl

theorem call_verifier {a : List (M.Γ M.k₀)} {b : List (M.Γ M.k₁)} {t : Nat}
    (h : TM2OutputsInTime M a (some b) t) :
    Run (tm M e).step (liftCfg (initList M a)) (haltList (tm M e) b) t := by
  obtain ⟨⟨j,hj⟩,hle⟩ := h
  refine ⟨j,hle,?_⟩
  change (flip bind (tm M e).step)^[j] ((some (initList M a)).map liftCfg) = _
  rw [lift_iter, hj]
  exact congrArg some (halt_lift b)

@[simp] theorem inpMem (i r u : Word) (s : Store M) : mem M i r u s (.inl .inp) = i := rfl
@[simp] theorem revMem (i r u : Word) (s : Store M) : mem M i r u s (.inl .rev) = r := rfl
@[simp] theorem tokMem (i r u : Word) (s : Store M) : mem M i r u s (.inl .tokens) = u := rfl
@[simp] theorem oldMem (i r u : Word) (s : Store M) (k : M.K) : mem M i r u s (.inr k) = s k := rfl

theorem getQ_spec (c : Stmt M) (v : M.σ) (o : Option Bool) (q rest r u : Word) (s : Store M) :
    TM2.stepAux (getQ M c) (v,o) (mem M (frame q rest) r u s) =
    TM2.stepAux c (v,q[0]?) (mem M (frame (q.drop 1) rest) r u s) := by
  cases q with
  | nil =>
    change TM2.stepAux (getQ M c) (v,o) (mem M (false :: rest) r u s) = _
    simp [getQ,TM2.stepAux,frame,encode]; rfl
  | cons b t =>
    rw [frame_cons]
    simp [getQ,skipIn,popIn,fieldBit,TM2.stepAux]

theorem put_spec (bits : Word) (c : Stmt M) (v : M.σ × Option Bool) (i r u : Word) (s : Store M) :
    TM2.stepAux (put M bits c) v (mem M i r u s) =
    TM2.stepAux c v (mem M i (bits.reverse ++ r) u s) := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bs ih =>
    change TM2.stepAux (.push (.inl .rev) (fun _ => b) (put M bs c)) _ _ = _
    simp [TM2.stepAux,ih,List.reverse_cons,List.append_assoc]

theorem front_step (p : Phase) (i r u : Word) (s : Store M) :
    (tm M e).step (cfg p i r u s) =
    some (TM2.stepAux (prog M e (.inr p)) (M.initialState,none) (mem M i r u s)) := rfl

end BoundedWitnessReduction.PrefixVerifier.Machine

/- Correctness and running time of the prefix verifier's preprocessing phases. -/
namespace BoundedWitnessReduction.PrefixVerifier.Machine
open Turing Computability ComplexityTheory

variable {M : FinTM2} {e : M.Γ M.k₀ ≃ Bool}

def fieldLabel (f : Bool) : Phase := if f then .first else .second
def afterField (f : Bool) : Phase := if f then .second else .count
def fieldBytes (f : Bool) (s : Word) : Word := if f then frame s [] else encode s
def oneFieldBit (f b : Bool) := if f then fieldBit b else singleBit b

theorem bytes_cons (f b : Bool) (s : Word) :
    fieldBytes f (b::s) = oneFieldBit f b ++ fieldBytes f s := by cases f <;> rfl

private theorem finish_field (f : Bool) (q rest out tok : Word) (s : Store M)
    (h : q = [] ∨ ∃ t, q = false :: t) :
    Run (tm M e).step (cfg (fieldLabel f) (frame q rest) out tok s)
      (cfg (afterField f) (frame q.tail rest) ((fieldBytes f []).reverse ++ out) tok s) 1 := by
  apply Run.one
  rw [front_step]
  rcases h with rfl | ⟨t,rfl⟩ <;> cases f <;>
    simp [fieldLabel,afterField,prog,field,getQ_spec,fieldBytes,put_spec,jump,TM2.stepAux,cfg] <;> rfl

private theorem next_field (f : Bool) (t rest out tok : Word) (s : Store M) :
    Run (tm M e).step (cfg (fieldLabel f) (frame (true::t) rest) out tok s)
      (cfg (fieldLabel f) (frame (t.drop 5) rest)
        ((oneFieldBit f (t[2]?.getD false)).reverse ++ out) tok s) 1 := by
  apply Run.one
  rw [front_step]
  cases f <;>
    simp only [fieldLabel,prog,field,Bool.false_eq_true,if_false,if_true,
      getQ_spec,List.getElem?_cons_zero,List.drop_succ_cons,List.drop_zero]

  all_goals cases hb : t[2]? with
  | none => simp [hb,oneFieldBit,put_spec,getQ_spec,List.drop_drop,jump,TM2.stepAux,cfg]; rfl
  | some b => cases b <;> simp [hb,oneFieldBit,put_spec,getQ_spec,List.drop_drop,jump,TM2.stepAux,cfg] <;> rfl

theorem field_run (f : Bool) (q rest out tok : Word) (s : Store M) :
    Run (tm M e).step (cfg (fieldLabel f) (frame q rest) out tok s)
      (cfg (afterField f) (frame (readField q).2 rest)
        ((fieldBytes f (readField q).1).reverse ++ out) tok s) (q.length+1) := by
  rcases q with _ | ⟨_ | _,t⟩
  · rw [readField]; exact finish_field f [] rest out tok s (Or.inl rfl)
  · rw [readField]
    exact (finish_field f (false::t) rest out tok s (Or.inr ⟨_,rfl⟩)).mono (by simp)
  · rw [readField]
    have step := next_field (e := e) f t rest out tok s
    have tail := field_run f (t.drop 5) rest ((oneFieldBit f (t[2]?.getD false)).reverse ++ out) tok s
    have joined := step.trans tail
    rw [bytes_cons, List.reverse_append, List.append_assoc]
    apply joined.mono
    simp; omega
termination_by q.length
decreasing_by simp

theorem count_run (q rest out : Word) (base : Nat) (s : Store M) :
    Run (tm M e).step (cfg .count (frame q rest) out (List.replicate base true) s)
      (cfg .cert rest out (List.replicate (base + fuelCount q) true) s) (q.length+1) := by
  cases q with
  | nil =>
    apply Run.one
    rw [front_step]
    simp [prog,getQ_spec,skipIn,jump,TM2.stepAux,cfg,fuelCount]; rfl
  | cons b t =>
    have step : Run (tm M e).step (cfg .count (frame (b::t) rest) out (List.replicate base true) s)
        (cfg .count (frame (t.drop 2) rest) out (List.replicate (base+1) true) s) 1 := by
      apply Run.one
      rw [front_step]
      simp [prog,getQ_spec,TM2.stepAux,jump,cfg,List.replicate_succ]; rfl
    have tail := count_run (t.drop 2) rest out (base+1) s
    have hcount : base + 1 + fuelCount (t.drop 2) = base + fuelCount (b::t) := by
      simp [fuelCount]; omega
    rw [hcount] at tail
    apply (step.trans tail).mono
    simp; omega
termination_by q.length
decreasing_by simp

theorem cert_run (t out : Word) (k : Nat) (s : Store M) :
    Run (tm M e).step (cfg .cert (encode t) out (List.replicate k true) s)
      (cfg .clear [] ((encode (t.take k)).reverse ++ out) (List.replicate (k-t.length) true) s)
      (t.length+1) := by
  induction t generalizing out k with
  | nil =>
    apply Run.one
    rw [front_step]
    simp [prog,popIn,jump,TM2.stepAux,cfg,show encode [] = [] from rfl]; rfl
  | cons b t ih =>
    cases k with
    | zero =>
      have step : Run (tm M e).step (cfg .cert (encode (b::t)) out [] s)
          (cfg .cert (encode t) out [] s) 1 := by
        apply Run.one; rw [front_step]
        cases b <;> simp [prog,encode_cons,singleBit,popIn,skipIn,useToken,TM2.stepAux,jump,cfg] <;> rfl
      simpa [encode,Nat.add_comm] using step.trans (ih out 0)
    | succ k =>
      have step : Run (tm M e).step (cfg .cert (encode (b::t)) out (List.replicate (k+1) true) s)
          (cfg .cert (encode t) ((singleBit b).reverse ++ out) (List.replicate k true) s) 1 := by
        apply Run.one; rw [front_step]
        cases b <;> simp [prog,encode_cons,singleBit,popIn,skipIn,useToken,put_spec,TM2.stepAux,
          jump,cfg,List.replicate_succ] <;> rfl
      simpa [encode_cons,List.reverse_append,List.append_assoc,Nat.add_comm,Nat.add_left_comm,
        Nat.add_assoc] using step.trans (ih ((singleBit b).reverse ++ out) k)

theorem clear_run (out : Word) (k : Nat) (s : Store M) :
    Run (tm M e).step (cfg .clear [] out (List.replicate k true) s)
      (cfg .move [] out [] s) (k+1) := by
  induction k with
  | zero =>
    apply Run.one; rw [front_step]; simp [prog,jump,TM2.stepAux,cfg]; rfl
  | succ k ih =>
    have step : Run (tm M e).step (cfg .clear [] out (List.replicate (k+1) true) s)
        (cfg .clear [] out (List.replicate k true) s) 1 := by
      apply Run.one; rw [front_step]; simp [prog,jump,TM2.stepAux,cfg,List.replicate_succ]; rfl
    simpa [Nat.add_comm] using step.trans ih

theorem move_run (out : Word) (s : Store M) :
    Run (tm M e).step (cfg .move [] out [] s)
      (liftCfg ⟨some M.main,M.initialState,
        Function.update s M.k₀ ((out.map e.symm).reverse ++ s M.k₀)⟩) (out.length+1) := by
  induction out generalizing s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front_step]; simp [prog,liftCfg,TM2.stepAux]; rfl
  | cons b out ih =>
    have step : Run (tm M e).step (cfg .move [] (b::out) [] s)
        (cfg .move [] out [] (Function.update s M.k₀ (e.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front_step]; simp [prog,jump,TM2.stepAux,cfg]; rfl
    have joined := step.trans (ih _)
    simp only [Function.update_self,Function.update_idem] at joined
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using joined

end BoundedWitnessReduction.PrefixVerifier.Machine

/- Membership in the pinned NP class of the bounded prefix query language. -/
namespace BoundedWitnessReduction.PrefixVerifier
open Turing Computability ComplexityTheory Machine

private theorem enc_len (a : Word) : (encode a).length = 3*a.length := by
  induction a with
  | nil => rfl
  | cons b a ih => rw [encode_cons,List.length_append,ih]; change 3 + _ = _; simp; omega

private theorem frame_len (a b : Word) : (frame a b).length = 6*a.length + 1 + b.length := by
  simp [frame,BitstringEncoding.length_delimit,enc_len]; omega

private theorem init_eq {M : FinTM2} {e : M.Γ M.k₀ ≃ Bool} (i : Word) :
    initList (tm M e) i = cfg .first i [] [] (fun _ => []) := by
  simp only [initList,cfg]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl

private theorem old_init {M : FinTM2} (a : List (M.Γ M.k₀)) :
    (⟨some M.main,M.initialState,Function.update (fun _ => []) M.k₀ a⟩ : M.Cfg) =
      initList M a := by
  simp only [initList]; congr 1; funext k
  by_cases h : k = M.k₀
  · subst h; simp
  · rw [Function.update_of_ne h,dif_neg h]

private theorem prep_run {M : FinTM2} {e : M.Γ M.k₀ ≃ Bool} (q w : Word) :
    let raw := frame q (encode w)
    let input := prepare (q,w)
    let result := frame input.1 (encode input.2)
    Run (tm M e).step (initList (tm M e) raw) (liftCfg (initList M (result.map e.symm)))
      (20*(raw.length+1)) ∧ result.length ≤ 20*(raw.length+1) := by
  let x := readField q
  let p := readField x.2
  let k := fuelCount p.2
  let result := frame x.1 (encode (p.1 ++ w.take k))
  have a := field_run (e := e) true q (encode w) [] [] (fun _ => [])
  have b := field_run (e := e) false x.2 (encode w) (frame x.1 []).reverse [] (fun _ => [])
  have c := count_run (e := e) p.2 (encode w)
    ((encode p.1).reverse ++ (frame x.1 []).reverse) 0 (fun _ => [])
  have d := cert_run (e := e) w ((encode p.1).reverse ++ (frame x.1 []).reverse) k (fun _ => [])
  have er := clear_run (e := e) result.reverse (k-w.length) (fun _ => [])
  have mv := move_run (e := e) result.reverse (fun _ => [])
  have wire : (encode (w.take k)).reverse ++ ((encode p.1).reverse ++ (frame x.1 []).reverse) =
      result.reverse := by simp [result,frame,encode_append,List.reverse_append,List.append_assoc]
  simp only [fieldLabel,afterField,fieldBytes,if_true,List.append_nil] at a
  simp only [fieldLabel,afterField,fieldBytes,Bool.false_eq_true,if_false] at b
  simp only [Nat.zero_add] at c
  rw [wire] at d
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,old_init] at mv
  have run := ((((a.trans b).trans c).trans d).trans er).trans mv
  have hx : x.1.length + x.2.length ≤ q.length := read_bounds q
  have hp : p.1.length + p.2.length ≤ x.2.length := read_bounds x.2
  have hk : k ≤ p.2.length := by dsimp [k,fuelCount]; omega
  have hr : result.length ≤ 9*q.length + 3*w.length + 1 := by
    simp only [result,frame_len,enc_len,List.length_append,List.length_take]
    omega
  change Run _ (initList _ (frame q (encode w))) (liftCfg (initList M (result.map e.symm))) _ ∧ _
  rw [init_eq]
  constructor
  · apply run.mono
    rw [frame_len q (encode w),enc_len w]; omega
  · change result.length ≤ 20*((frame q (encode w)).length+1)
    rw [frame_len q (encode w),enc_len w]; omega

private theorem poly_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c => simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem wrapsVerifier : WrapsVerifier := by
  intro R ⟨m⟩
  let cost : Polynomial Nat := 20*(Polynomial.X+1)
  refine ⟨{
    tm := tm m.tm m.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := m.outputAlphabet
    time := cost + m.time.comp cost
    outputsFun := fun z => ?_ }⟩
  let raw := frame z.1 (encode z.2)
  let data := prepare z
  let prepared := frame data.1 (encode data.2)
  obtain ⟨run,bound⟩ := prep_run (M := m.tm) (e := m.inputAlphabet) z.1 z.2
  have runR := call_verifier (e := m.inputAlphabet) (m.outputsFun data)
  have total := run.trans runR
  have hc : cost.eval raw.length = 20*(raw.length+1) := by simp [cost]
  have hb : m.time.eval prepared.length ≤ m.time.eval (cost.eval raw.length) := by
    apply poly_mono; rw [hc]; exact bound
  have timeBound : 20*(raw.length+1) + m.time.eval prepared.length ≤
      (cost + m.time.comp cost).eval raw.length := by
    rw [Polynomial.eval_add,Polynomial.eval_comp]
    exact Nat.add_le_add (Nat.le_of_eq hc.symm) hb
  change TM2OutputsInTime (tm m.tm m.inputAlphabet) (List.map id raw) _ _
  erw [List.map_id]
  apply Classical.choice
  obtain ⟨t,ht,he⟩ := total.mono timeBound
  exact ⟨⟨⟨t,he⟩,ht⟩⟩

theorem prefixQueriesInNP : PrefixQueriesInNP := prefixQueries_of_wrapper wrapsVerifier

end BoundedWitnessReduction.PrefixVerifier

/- Two independent machine constructions suffice for the remaining runtime
obligation. The loop consumes one input-budget bit per step. -/

namespace BoundedWitnessReduction.Loop
open ComplexityTheory

abbrev Update := Word × Word × Word → Word

def start (oracle : DecisionProblem) (z : Word × Word) : Word :=
  if oracle (queryWord z.1 [] z.2.length) then [true] else []

def next (R : Verifier) (oracle : DecisionProblem) (z : Word × Word × Word) : Word :=
  match z.2.1 with
  | [] => []
  | tag :: p =>
    if R (z.1,p) then tag :: p
    else tag :: (p ++ [!(oracle (queryWord z.1 (p ++ [false]) z.2.2.length))])

def run (update : Update) (x : Word) : Word → Word → Word
  | [], s => s
  | _::fuel, s => run update x fuel (update (x,s,fuel))

theorem start_size (oracle : DecisionProblem) (z : Word × Word) : (start oracle z).length ≤ 1 := by
  unfold start; split <;> decide

theorem next_size (R : Verifier) (oracle : DecisionProblem) (x s fuel : Word) :
    (next R oracle (x,s,fuel)).length ≤ s.length + 1 := by
  cases s with
  | nil => change 0 ≤ 1; decide
  | cons tag p => simp only [next]; split <;> simp

private theorem run_failed (R : Verifier) (o : DecisionProblem) (x fuel : Word) :
    run (next R o) x fuel [] = [] := by
  induction fuel with
  | nil => rfl
  | cons b f ih => exact ih

private theorem hit_stays (R : Verifier) (o : DecisionProblem) (x p fuel : Word)
    (h : R (x,p) = true) : run (next R o) x fuel (true::p) = true::p := by
  induction fuel with
  | nil => rfl
  | cons b f ih => simpa only [run,next,h,if_true] using ih

private theorem run_live (R : Verifier) (o : DecisionProblem) (x fuel p : Word) :
    run (next R o) x fuel (true :: p) =
      true :: descend (fun w => R (x,w)) (fun w k => o (queryWord x w k)) fuel.length p := by
  induction fuel generalizing p with
  | nil => rfl
  | cons b fuel ih =>
    by_cases doneHere : R (x,p) = true
    · rw [hit_stays _ _ _ _ _ doneHere]; simp [descend,doneHere]
    · cases h : o (queryWord x (p ++ [false]) fuel.length) <;>
        simp [run,next,descend,doneHere,h,ih]

theorem run_eq_finder (R : Verifier) (o : DecisionProblem) (z : Word × Word) :
    run (next R o) z.1 z.2 (start o z) = finder R o z := by
  cases h : o (queryWord z.1 [] z.2.length) <;>
    simp [start,finder,h,run_failed,run_live]

/-- Polynomial time for building the first state and for one explicit update. -/
def LocalOperations : Prop :=
  ∀ (R : Verifier) (o : DecisionProblem), IsPolyTime R → IsPolyTime o →
    IsPolyTime (start o) ∧ IsPolyTime (next R o)

/-- Closure of polynomial time under a unary-bounded loop with a one-bit
    initial state and at most one bit of state growth per iteration. -/
def UnaryIteration : Prop :=
  ∀ (init : Word × Word → Word) (step : Update), IsPolyTime init → IsPolyTime step →
    (∀ z, (init z).length ≤ 1) →
    (∀ x s fuel, (step (x,s,fuel)).length ≤ s.length+1) →
    IsPolyTime (fun z : Word × Word => run step z.1 z.2 (init z))

theorem finder_time_of_local_and_loop (localOps : LocalOperations) (loop : UnaryIteration) :
    FinderPolyTime := by
  intro R o hr ho
  obtain ⟨ha,hb⟩ := localOps R o hr ho
  simpa only [run_eq_finder] using loop (start o) (next R o) ha hb (start_size o) (next_size R o)

end BoundedWitnessReduction.Loop

namespace BoundedWitnessReduction
open ComplexityTheory
theorem boundedSearch_of_local_and_iteration
    (oneStep : Loop.LocalOperations) (boundedLoop : Loop.UnaryIteration) :
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ R : Verifier, IsPolyTime R →
      ∃ find : Word × Word → Word, IsPolyTime find ∧ ∀ x budget : Word,
        (find (x,budget) = [] ↔ ¬ ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true) ∧
        (find (x,budget) ≠ [] → ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true ∧
          find (x,budget) = true :: w) :=
  search_of_prefix_and_loop PrefixVerifier.prefixQueriesInNP
    (Loop.finder_time_of_local_and_loop oneStep boundedLoop)
end BoundedWitnessReduction

/-
# Полиномиальное время инициализации и одного шага поиска

Вход шага состоит из исходной строки, текущего состояния и остатка бюджета в унарной
записи. Конечные автоматы готовят запросы для двух полиномиальных подпрограмм.
Машина `Record` сохраняет вход и добавляет к нему бит ответа каждой подпрограммы.
По этим двум битам последний автомат возвращает обновлённое состояние.

Итоговая теорема `BoundedWitnessReduction.Local.localOperations` доказывает обе части
`Loop.LocalOperations` в модели FinTM2 из formal-conjectures.
-/

namespace BoundedWitnessReduction.Local
open Turing ComplexityTheory PrefixVerifier.Machine
abbrev Poly {A B : Type} (ea : A → Word) (eb : B → Word) (f : A → B) :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

theorem compose {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : B → C} (hf : Poly ea eb f) (hg : Poly eb ec g) : Poly ea ec (g ∘ f) :=
  let ⟨m⟩ := hf; let ⟨n⟩ := hg; ⟨TM2Composition.compComputable m n⟩

def bit (b : Bool) : Word := [b]
def tagged {A : Type} (enc : A → Word) (z : Bool × A) : Word := z.1 :: enc z.2
end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction.Local
open Turing ComplexityTheory PrefixVerifier.Machine

structure Scanner where
  Q : Type
  [finite : Fintype Q]
  initial : Q
  read : Q → Bool → Q × Word
  finish : Q → Word

namespace Scanner
variable (S : Scanner)

def scan : S.Q → Word → Word
  | q, [] => S.finish q
  | q, b::w => (S.read q b).2 ++ scan (S.read q b).1 w

def emit {Q : Type} (bits : Word) (cont : TM2.Stmt (fun _ : Bool => Bool) Q (Option Bool)) :=
  bits.foldr (fun b s => .push true (fun _ => b) s) cont

def prog : Option S.Q → TM2.Stmt (fun _ : Bool => Bool) (Option S.Q) (Option Bool)
  | some q =>
    let go := fun b => emit (S.read q b).2 (.goto fun _ => some (S.read q b).1)
    .pop false (fun _ o => o) <| .branch Option.isSome
      (.branch (fun o => o.getD false) (go true) (go false))
      (emit (S.finish q) (.goto fun _ => none))
  | none => .pop true (fun _ o => o) <| .branch Option.isSome
      (.push false (fun o => o.getD false) (.goto fun _ => none))
      (.load (fun _ => none) .halt)

def tm : FinTM2 :=
  letI := S.finite
  { K := Bool, k₀ := false, k₁ := false, Γ := fun _ => Bool,
    Λ := Option S.Q, main := some S.initial, σ := Option Bool,
    initialState := none, m := S.prog }

def mem (i a : Word) : Bool → Word | false => i | true => a
@[simp] theorem upd_i (i a i' : Word) :
    Function.update (mem i a) false i' = mem i' a := by funext k; cases k <;> simp [mem]
@[simp] theorem upd_a (i a a' : Word) :
    Function.update (mem i a) true a' = mem i a' := by funext k; cases k <;> simp [mem]
@[simp] theorem inp (i a : Word) : mem i a false = i := rfl
@[simp] theorem aux (i a : Word) : mem i a true = a := rfl

def cfg (q : Option S.Q) (o : Option Bool) (i a : Word) : S.tm.Cfg := ⟨some q,o,mem i a⟩

theorem emit_eval {Q : Type} (bits : Word) (cont : TM2.Stmt (fun _ : Bool => Bool) Q (Option Bool))
    (o : Option Bool) (i a : Word) : TM2.stepAux (emit bits cont) o (mem i a) =
      TM2.stepAux cont o (mem i (bits.reverse ++ a)) := by
  induction bits generalizing a with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push true (fun _ => b) (emit t cont)) _ _ = _
    simp [TM2.stepAux,ih,List.reverse_cons,List.append_assoc]

theorem read_run (q : S.Q) (i a : Word) (o : Option Bool) :
    ∃ o', Run S.tm.step (S.cfg (some q) o i a)
      (S.cfg none o' [] ((S.scan q i).reverse ++ a)) (i.length+1) := by
  induction i generalizing q a o with
  | nil =>
    refine ⟨none,Run.one ?_⟩
    change some (TM2.stepAux (S.prog (some q)) o (mem [] a)) = _
    simp [prog,TM2.stepAux,emit_eval,scan,cfg]; rfl
  | cons b t ih =>
    have step : Run S.tm.step (S.cfg (some q) o (b::t) a)
        (S.cfg (some (S.read q b).1) (some b) t ((S.read q b).2.reverse ++ a)) 1 := by
      apply Run.one
      change some (TM2.stepAux (S.prog (some q)) o (mem (b::t) a)) = _
      cases b <;> simp [prog,TM2.stepAux,emit_eval,cfg] <;> rfl
    obtain ⟨o',rest⟩ := ih (S.read q b).1 ((S.read q b).2.reverse ++ a) (some b)
    exact ⟨o',by simpa [scan,List.reverse_append,List.append_assoc,Nat.add_comm] using step.trans rest⟩

theorem reverse_run (a i : Word) (o : Option Bool) :
    Run S.tm.step (S.cfg none o i a) (haltList S.tm (a.reverse ++ i)) (a.length+1) := by
  induction a generalizing i o with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (S.prog none) o (mem i [])) = _
    simp [prog,TM2.stepAux]
    congr 2; funext k; cases k <;> rfl
  | cons b t ih =>
    have step : Run S.tm.step (S.cfg none o i (b::t)) (S.cfg none (some b) (b::i) t) 1 := by
      apply Run.one
      change some (TM2.stepAux (S.prog none) o (mem i (b::t))) = _
      simp [prog,TM2.stepAux,cfg]; rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using step.trans (ih (b::i) (some b))

theorem polynomial {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (correct : ∀ x, S.scan S.initial (ea x) = eb (f x)) : Poly ea eb f := by
  classical
  let _ := S.finite
  let lengths (q : S.Q) := (S.finish q).length + (S.read q true).2.length + (S.read q false).2.length
  let K := Finset.univ.sup lengths
  have atQ (q : S.Q) : lengths q ≤ K := Finset.le_sup (f := lengths) (Finset.mem_univ q)
  have length_bound (q : S.Q) (w : Word) : (S.scan q w).length ≤ (w.length+1)*K := by
    induction w generalizing q with
    | nil =>
      have h := atQ q
      simp only [lengths] at h; simpa [scan] using (show (S.finish q).length ≤ K by omega)
    | cons b t ih =>
      have h := atQ q
      have h' := ih (S.read q b).1
      have hb : (S.read q b).2.length ≤ K := by cases b <;> dsimp [lengths] at h <;> omega
      simp only [scan,List.length_append,List.length_cons]
      rw [Nat.succ_mul (t.length+1) K]; omega
  refine ⟨{
    tm := S.tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2 + (Polynomial.X+1)*Polynomial.C K
    outputsFun := fun x => ?_ }⟩
  have init : initList S.tm (ea x) = S.cfg (some S.initial) none (ea x) [] := by
    simp only [initList,cfg]; congr 1; funext k; cases k <;> rfl
  apply Classical.choice
  obtain ⟨o,h₁⟩ := S.read_run S.initial (ea x) [] none
  simp only [List.append_nil] at h₁
  have h₂ := S.reverse_run (S.scan S.initial (ea x)).reverse [] o
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have run := h₁.trans h₂
  rw [← init,correct] at run
  have bound := length_bound S.initial (ea x)
  rw [correct] at bound
  change Nonempty (TM2OutputsInTime S.tm (List.map id (ea x)) (some (List.map id (eb (f x)))) _)
  erw [List.map_id,List.map_id]
  obtain ⟨t,ht,he⟩ := run
  exact ⟨⟨⟨t,he⟩,by simp; omega⟩⟩

end Scanner
end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction.Local.Record
open Turing ComplexityTheory PrefixVerifier.Machine

variable (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

-- Run a Boolean subroutine with a saved copy of its input. Its halt becomes
-- a return to the short instruction that prefixes the answer to the copy.
def call : TM2.Stmt M.Γ M.Λ M.σ → Stmt M
  | .push k f q => .push (.inr k) (fun v => f v.1) (call q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o,v.2)) (call q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o,v.2)) (call q)
  | .load f q => .load (fun v => (f v.1,v.2)) (call q)
  | .branch f p q => .branch (fun v => f v.1) (call p) (call q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .cert

def program : M.Λ ⊕ Phase → Stmt M
  | .inl l => call M (M.m l)
  | .inr .first => .pop (.inl .inp) (fun v o => (v.1,o)) <| .branch (·.2.isSome)
      (.push (.inl .rev) (fun v => v.2.getD false) (jump M .first)) (jump M .second)
  | .inr .second => .pop (.inl .rev) (fun v o => (v.1,o)) <| .branch (·.2.isSome)
      (.push (.inl .inp) (fun v => v.2.getD false)
        (.push (.inr M.k₀) (fun v => ei.symm (v.2.getD false)) (jump M .second)))
      (.load (fun v => (v.1,none)) (.goto fun _ => .inl M.main))
  | .inr _ => .pop (.inr M.k₁) (fun v o => (v.1,o.map eo)) <|
      .push (.inl .inp) (fun v => v.2.getD false) (.load (fun _ => (M.initialState,none)) .halt)

def machine : FinTM2 :=
  { PrefixVerifier.Machine.tm M ei with k₁ := .inl .inp, m := program M ei eo }

variable {M ei eo}
def pre (p : Phase) (i a : Word) (s : Store M) : (machine M ei eo).Cfg :=
  ⟨some (.inr p),(M.initialState,none),mem M i a [] s⟩

def embed (input : Word) (c : M.Cfg) : (machine M ei eo).Cfg :=
  ⟨some (c.l.elim (.inr .cert) Sum.inl),(c.var,none),mem M input [] [] c.stk⟩

theorem call_aux (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Store M) (w : Word) :
    TM2.stepAux (call M q) (v,none) (mem M w [] [] s) =
      embed (ei := ei) (eo := eo) w (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push _ _ _ ih | pop _ _ _ ih => simp only [call,TM2.stepAux,upd_old]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [call,TM2.stepAux]; exact ih _ _
  | branch f _ _ h₁ h₂ => simp only [call,TM2.stepAux,h₁,h₂]; cases f v <;> rfl
  | goto | halt => rfl

theorem call_step (w : Word) (a b : M.Cfg) (h : M.step a = some b) :
    (machine M ei eo).step (embed w a) = some (embed w b) := by
  rcases a with ⟨_ | l,v,s⟩
  · cases h
  · change some (TM2.stepAux (M.m l) v s) = some b at h
    cases h
    change some (TM2.stepAux (call M (M.m l)) (v,none) (mem M w [] [] s)) = _
    rw [call_aux (ei := ei) (eo := eo)]
    rfl

theorem front (p : Phase) (i a : Word) (s : Store M) :
    (machine M ei eo).step (pre p i a s) =
      some (TM2.stepAux (program M ei eo (.inr p)) (M.initialState,none) (mem M i a [] s)) := rfl

theorem copy_run (w a : Word) (s : Store M) :
    Run (machine M ei eo).step (pre .first w a s) (pre .second [] (w.reverse ++ a) s)
      (w.length+1) := by
  induction w generalizing a with
  | nil => apply Run.one; rw [front]; simp [program,jump,TM2.stepAux,pre]; rfl
  | cons b w ih =>
    have step : Run (machine M ei eo).step (pre .first (b::w) a s) (pre .first w (b::a) s) 1 := by
      apply Run.one; rw [front]; simp [program,jump,TM2.stepAux,pre]; rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using step.trans (ih (b::a))

theorem restore_run (a i : Word) (s : Store M) :
    Run (machine M ei eo).step (pre .second i a s)
      (embed (a.reverse ++ i) ⟨some M.main,M.initialState,
        Function.update s M.k₀ ((a.map ei.symm).reverse ++ s M.k₀)⟩) (a.length+1) := by
  induction a generalizing i s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front]; simp [program,TM2.stepAux,embed]; rfl
  | cons b a ih =>
    have step : Run (machine M ei eo).step (pre .second i (b::a) s)
        (pre .second (b::i) a (Function.update s M.k₀ (ei.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front]; simp [program,jump,TM2.stepAux,pre]; rfl
    have h := step.trans (ih (b::i) _)
    simp only [Function.update_self,Function.update_idem] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h

private theorem cleaned (w : Word) :
    (⟨none,(M.initialState,none),mem M w [] [] (fun _ => [])⟩ : (machine M ei eo).Cfg) =
      haltList (machine M ei eo) w := by
  simp only [haltList]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl

theorem answer (w : Word) (b : Bool) :
    Run (machine M ei eo).step (embed w (haltList M [eo.symm b]))
      (haltList (machine M ei eo) (b::w)) 1 := by
  have hs : (haltList M [eo.symm b]).stk =
      Function.update (fun k => ([] : List (M.Γ k))) M.k₁ [eo.symm b] := by
    funext k; by_cases h : k = M.k₁
    · subst k; simp [haltList]
    · simp [haltList,h,Function.update_of_ne]
  apply Run.one
  change some (TM2.stepAux (program M ei eo (.inr .cert)) (M.initialState,none)
    (mem M w [] [] (haltList M [eo.symm b]).stk)) = _
  rw [hs]
  have goalEnd := cleaned (M := M) (ei := ei) (eo := eo) (b::w)
  apply congrArg some
  refine Eq.trans ?_ goalEnd
  simp [program,TM2.stepAux]
  rfl

theorem polynomial {A : Type} {ea : A → Word} {f : A → Bool} (poly : Poly ea bit f) :
    Poly ea (tagged ea) (fun x => (f x,x)) := by
  obtain ⟨m⟩ := poly
  refine ⟨{
    tm := machine m.tm m.inputAlphabet m.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2*Polynomial.X + 3 + m.time
    outputsFun := fun x => ?_ }⟩
  let w := ea x
  have hinit : initList (machine m.tm m.inputAlphabet m.outputAlphabet) w =
      pre .first w [] (fun _ => []) := by
    simp only [initList,pre]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl
  have ho : (⟨some m.tm.main,m.tm.initialState,
      Function.update (fun _ => []) m.tm.k₀ (w.map m.inputAlphabet.symm)⟩ : m.tm.Cfg) =
      initList m.tm (w.map m.inputAlphabet.symm) := by
    simp only [initList]; congr 1; funext k; by_cases h : k = m.tm.k₀
    · subst k; simp
    · rw [Function.update_of_ne h,dif_neg h]
  have cp := copy_run (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) w [] (fun _ => [])
  have rs := restore_run (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) w.reverse [] (fun _ => [])
  simp only [List.append_nil,List.reverse_reverse,List.map_reverse,List.length_reverse] at cp rs
  rw [ho] at rs
  obtain ⟨⟨n,hn⟩,ht⟩ := m.outputsFun x
  have sim := TM2Composition.iter_sim (embed (ei := m.inputAlphabet) (eo := m.outputAlphabet) w)
    (call_step w) _ _ _ hn
  have rc : Run (machine m.tm m.inputAlphabet m.outputAlphabet).step
      (embed w (initList m.tm (w.map m.inputAlphabet.symm)))
      (embed w (haltList m.tm [m.outputAlphabet.symm (f x)])) (m.time.eval w.length) :=
    ⟨n,ht,sim⟩
  have run := ((cp.trans rs).trans rc).trans (answer w (f x))
  rw [← hinit] at run
  change TM2OutputsInTime (machine m.tm m.inputAlphabet m.outputAlphabet)
    (List.map id w) (some (List.map id (f x :: w))) _
  erw [List.map_id,List.map_id]
  apply Classical.choice
  obtain ⟨t,ht',he⟩ := run
  exact ⟨⟨⟨t,he⟩,by change t ≤ (2*Polynomial.X + 3 + m.time).eval w.length; simp; omega⟩⟩

end BoundedWitnessReduction.Local.Record

namespace BoundedWitnessReduction.Local
open PrefixVerifier

structure Rule where
  first : Bool → Word
  more : Bool → Word
  close : Bool → Word

def Rule.chunk (r : Rule) (seen b : Bool) := if seen then r.more b else r.first b

def Rule.render (r : Rule) : Bool → Word → Word
  | seen, [] => r.close seen
  | seen, b::t => r.chunk seen b ++ r.render true t

-- A terminal list consists of three bits per source bit.
def terminal (r : Rule) : Scanner where
  Q := Bool × Fin 3
  initial := (false,0)
  read := fun (seen,k) b => match k with
    | 0 => ((seen,1),[])
    | 1 => ((true,2),r.chunk seen b)
    | _ => ((seen,0),[])
  finish := fun q => r.close q.1

theorem terminal_run (r : Rule) (s : Word) (seen : Bool) :
    (terminal r).scan (seen,0) (encode s) = r.render seen s := by
  induction s generalizing seen with
  | nil => rfl
  | cons b t ih =>
    change [] ++ (r.chunk seen b ++ ([] ++ (terminal r).scan (true,0) (encode t))) = _
    simp [Rule.render,ih]

-- A nonterminal list uses six-bit slots followed by one separator.
def field (r : Rule) (rest : Scanner) : Scanner :=
  letI := rest.finite
  { Q := (Bool × Fin 6) ⊕ rest.Q
    initial := .inl (false,0)
    read := fun s b => match s with
      | .inr q => (.inr (rest.read q b).1,(rest.read q b).2)
      | .inl (seen,k) => match k with
        | 0 => if b then (.inl (seen,1),[]) else (.inr rest.initial,r.close seen)
        | 1 => (.inl (seen,2),[])
        | 2 => (.inl (seen,3),[])
        | 3 => (.inl (true,4),r.chunk seen b)
        | 4 => (.inl (seen,5),[])
        | _ => (.inl (seen,0),[])
    finish := fun s => match s with | .inr q => rest.finish q | .inl _ => [] }

private theorem field_rest (r : Rule) (rest : Scanner) (q : rest.Q) (w : Word) :
    (field r rest).scan (.inr q) w = rest.scan q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b t ih =>
    exact congrArg ((rest.read q b).2 ++ ·) (ih (rest.read q b).1)

theorem field_run (r : Rule) (rest : Scanner) (s w : Word) (seen : Bool) :
    (field r rest).scan (.inl (seen,0)) (frame s w) =
      r.render seen s ++ rest.scan rest.initial w := by
  induction s generalizing seen with
  | nil => exact congrArg (r.close seen ++ ·) (field_rest r rest rest.initial w)
  | cons b t ih =>
    change [] ++ ([] ++ ([] ++ (r.chunk seen b ++ ([] ++ ([] ++
      (field r rest).scan (.inl (true,0)) (frame t w)))))) = _
    simp [ih,Rule.render,List.append_assoc]

-- Read one saved answer before parsing the rest of the input.
def branch (yes no : Scanner) : Scanner :=
  letI := yes.finite; letI := no.finite
  { Q := Option (yes.Q ⊕ no.Q)
    initial := none
    read := fun s b => match s with
      | none => if b then (some (.inl yes.initial),[]) else (some (.inr no.initial),[])
      | some (.inl q) => (some (.inl (yes.read q b).1),(yes.read q b).2)
      | some (.inr q) => (some (.inr (no.read q b).1),(no.read q b).2)
    finish := fun s => match s with
      | none => [] | some (.inl q) => yes.finish q | some (.inr q) => no.finish q }

private theorem branch_yes (yes no : Scanner) (q : yes.Q) (w : Word) :
    (branch yes no).scan (some (.inl q)) w = yes.scan q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact congrArg ((yes.read q b).2 ++ ·) (ih _)

private theorem branch_no (yes no : Scanner) (q : no.Q) (w : Word) :
    (branch yes no).scan (some (.inr q)) w = no.scan q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact congrArg ((no.read q b).2 ++ ·) (ih _)

def Scanner.output (s : Scanner) := s.scan s.initial

theorem branch_run (yes no : Scanner) (b : Bool) (w : Word) :
    (branch yes no).output (b::w) = (if b then yes else no).output w := by
  cases b
  · exact branch_no yes no no.initial w
  · exact branch_yes yes no yes.initial w

theorem field_output (r : Rule) (rest : Scanner) (s w : Word) :
    (field r rest).output (frame s w) = r.render false s ++ rest.output w :=
  field_run r rest s w false

theorem terminal_output (r : Rule) (s : Word) :
    (terminal r).output (encode s) = r.render false s := terminal_run r s false

end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction.Local
open ComplexityTheory PrefixVerifier

private def uniform (f : Bool → Word) (close : Bool → Word) : Rule := ⟨f,f,close⟩
private def allBits (f : Bool → Word) (endBits : Word) : Rule := uniform f (fun _ => endBits)
private def skipFirst (f : Bool → Word) (endBits : Word) : Rule := ⟨fun _ => [],f,fun _ => endBits⟩

private theorem seen_render (r : Rule) (s : Word) :
    r.render true s = s.flatMap r.more ++ r.close true := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [Rule.render,Rule.chunk,ih,List.append_assoc]

private theorem all_render (f : Bool → Word) (endBits s : Word) :
    (allBits f endBits).render false s = s.flatMap f ++ endBits := by
  cases s with
  | nil => rfl
  | cons b t => simp [Rule.render,Rule.chunk,seen_render,allBits,uniform,List.append_assoc]

private theorem skip_render (f : Bool → Word) (endBits s : Word) :
    (skipFirst f endBits).render false s = s.tail.flatMap f ++ endBits := by
  cases s with
  | nil => rfl
  | cons b t => simp [Rule.render,Rule.chunk,seen_render,skipFirst]

private theorem single_blocks (s : Word) : s.flatMap singleBit = encode s := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [encode_cons,ih]

private theorem frame_blocks (s rest : Word) :
    frame s rest = s.flatMap fieldBit ++ false :: rest := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [frame_cons,ih,List.append_assoc]

private theorem zero_blocks (s : Word) :
    s.flatMap (fun _ => singleBit false) = encode (List.replicate s.length false) := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [List.replicate_succ,encode_cons,ih]

private def rawEncoder : Scanner where
  Q := Unit
  initial := ()
  read := fun _ b => ((),singleBit b)
  finish := fun _ => []

private theorem rawEncoder_correct (w : Word) : rawEncoder.output w = encode w := by
  induction w with
  | nil => rfl
  | cons b t ih => exact congrArg (singleBit b ++ ·) ih

private theorem rawEncode : Poly (id : Word → Word) encode id :=
  rawEncoder.polynomial rawEncoder_correct

abbrev PairInput := Word × Word
abbrev StepInput := Word × Word × Word

private def pairEncoding (z : PairInput) := frame z.1 (encode z.2)
private def stepEncoding (z : StepInput) := frame z.1 (frame z.2.1 (encode z.2.2))
private def initialQuery (z : PairInput) := queryWord z.1 [] z.2.length
private def verifierArg (z : StepInput) : PairInput := (z.1,z.2.1.tail)
private def nextQuery (z : StepInput) := queryWord z.1 (z.2.1.tail ++ [false]) z.2.2.length

private def discard := allBits (fun _ => []) []
private theorem discard_render (s : Word) : discard.render false s = [] := by
  rw [discard,all_render]
  induction s with
  | nil => rfl
  | cons b t ih => exact ih

private def fuelRule := allBits (fun _ => singleBit false) []
private def startPrep := field (allBits fieldBit [false,false]) (terminal fuelRule)
private def verifyPrep := field (allBits fieldBit [false])
  (field (skipFirst singleBit []) (terminal discard))
private def queryPrep := field (allBits fieldBit [false])
  (field (skipFirst fieldBit (fieldBit false ++ [false])) (terminal fuelRule))

private theorem startPrep_correct (z : PairInput) : startPrep.output (pairEncoding z) = initialQuery z := by
  rcases z with ⟨x,fuel⟩
  change startPrep.output (frame x (encode fuel)) = frame x (frame [] (encode (List.replicate fuel.length false)))
  rw [startPrep,field_output,terminal_output]
  simp [all_render,fuelRule,zero_blocks,frame_blocks,List.append_assoc]

private theorem verifyPrep_correct (z : StepInput) :
    verifyPrep.output (stepEncoding z) = pairEncoding (verifierArg z) := by
  rcases z with ⟨x,s,fuel⟩
  change verifyPrep.output (frame x (frame s (encode fuel))) = frame x (encode s.tail)
  rw [verifyPrep,field_output,field_output,terminal_output]
  simp [all_render,skip_render,discard,single_blocks,frame_blocks,List.append_assoc]

private theorem queryPrep_correct (z : StepInput) : queryPrep.output (stepEncoding z) = nextQuery z := by
  rcases z with ⟨x,s,fuel⟩
  change queryPrep.output (frame x (frame s (encode fuel))) =
    frame x (frame (s.tail ++ [false]) (encode (List.replicate fuel.length false)))
  rw [queryPrep,field_output,field_output,terminal_output]
  simp [all_render,skip_render,fuelRule,zero_blocks,frame_blocks,List.append_assoc]

private def updateWith (oAnswer rAnswer : Bool) (s : Word) : Word :=
  match s with
  | [] => []
  | tag :: p => if rAnswer then tag :: p else tag :: (p ++ [!oAnswer])

private def leaf (oAnswer rAnswer : Bool) : Scanner := field discard
  (field (uniform singleBit (fun seen => if seen && !rAnswer then singleBit (!oAnswer) else []))
    (terminal discard))

private theorem leaf_correct (oAnswer rAnswer : Bool) (z : StepInput) :
    (leaf oAnswer rAnswer).output (stepEncoding z) = encode (updateWith oAnswer rAnswer z.2.1) := by
  rcases z with ⟨x,s,fuel⟩
  change (leaf oAnswer rAnswer).output (frame x (frame s (encode fuel))) = encode (updateWith oAnswer rAnswer s)
  rw [leaf,field_output,field_output,terminal_output]
  cases s with
  | nil => simp only [discard_render,List.nil_append,Rule.render,uniform,updateWith]; rfl
  | cons tag p =>
    cases rAnswer <;>
      simp [discard_render,Rule.render,Rule.chunk,uniform,seen_render,single_blocks,updateWith,
        encode_cons,encode_append]
    rfl

private def chooseUpdate := branch (branch (leaf true true) (leaf true false))
  (branch (leaf false true) (leaf false false))

private theorem finishUpdate : Poly (tagged (tagged stepEncoding)) encode
    (fun z => updateWith z.1 z.2.1 z.2.2.2.1) := by
  apply chooseUpdate.polynomial
  rintro ⟨o,r,z⟩
  change chooseUpdate.output (o :: r :: stepEncoding z) = encode (updateWith o r z.2.1)
  cases o <;> cases r <;> simp only [chooseUpdate,branch_run,if_true,if_false,Bool.false_eq_true,
    leaf_correct]

private def startFrom (b : Bool) : Word := if b then [true] else []
private theorem finishStart : Poly bit encode startFrom := by
  apply (branch (terminal (allBits (fun _ => []) (encode [true])))
    (terminal discard)).polynomial
  intro b
  cases b <;> rfl

theorem localOperations : Loop.LocalOperations := by
  intro R o hr ho
  have firstQuery : Poly pairEncoding id initialQuery := startPrep.polynomial startPrep_correct
  have verify : Poly stepEncoding pairEncoding verifierArg := verifyPrep.polynomial verifyPrep_correct
  have probe : Poly (tagged stepEncoding) id (fun z => nextQuery z.2) := by
    apply (branch queryPrep queryPrep).polynomial
    rintro ⟨b,z⟩
    change (branch queryPrep queryPrep).output (b :: stepEncoding z) = nextQuery z
    rw [branch_run,ite_self,queryPrep_correct]
  have oraclePoly : Poly encode bit o := ho
  have verifierPoly : Poly pairEncoding bit R := hr
  constructor
  · exact compose (compose (compose firstQuery rawEncode) oraclePoly) finishStart
  · have storeVerifier := Record.polynomial (compose verify verifierPoly)
    have storeOracle := Record.polynomial (compose (compose probe rawEncode) oraclePoly)
    have combined := compose (compose storeVerifier storeOracle) finishUpdate
    have equiv : (fun z : StepInput => updateWith (o (nextQuery z)) (R (verifierArg z)) z.2.1) =
        Loop.next R o := by
      funext ⟨x,s,fuel⟩
      cases s <;> rfl
    rw [← equiv]
    exact combined

end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction

end BoundedWitnessReduction

/-
# Полиномиальное время поиска с унарным бюджетом

Один вызов машины возвращает бит продолжения и закодированный результат. При продолжении
управляющая машина переносит результат на вход и запускает тот же код ещё раз.
При остановке она возвращает текущее состояние. Индукция по остатку бюджета даёт
общую оценку времени в `Iteration.fullRun`.

Теорема `BoundedWitnessReduction.Iteration.unaryIteration` замыкает вторую лемму.
`BoundedWitnessReduction.boundedWitnessSearch` объединяет её с первой леммой и
с верификатором префиксных запросов. Её формулировка совпадает с H1 из PR #145016.
-/

namespace BoundedWitnessReduction.Iteration
open Turing PrefixVerifier.Machine Local

inductive Mode | retain | iterate

abbrev Config (M : FinTM2) := TM2.Cfg (Γ M) (M.Λ ⊕ Phase) (M.σ × Option Bool)
variable (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

def halt : Stmt M := .load (fun _ => (M.initialState,none)) .halt
def restart : Stmt M := .load (fun _ => (M.initialState,none)) (.goto fun _ => .inl M.main)

/-- On return, either save the output before the original input or read a continuation bit.
The restart path drains and reloads the embedded machine even when its input and output
stacks coincide. -/
def program (mode : Mode) : M.Λ ⊕ Phase → Stmt M
  | .inl l => Record.call M (M.m l)
  | .inr .first => Record.program M ei eo (.inr .first)
  | .inr .second => Record.program M ei eo (.inr .second)
  | .inr .cert => match mode with
    | .retain => .push (.inl .inp) (fun _ => false) (jump M .count)
    | .iterate => .pop (.inr M.k₁) (fun v o => (v.1,o.map eo))
        (.branch (fun v => v.2.getD false) (jump M .count) (halt M))
  | .inr .count => .pop (.inr M.k₁) (fun v o => (v.1,o.map eo)) <|
      .branch (·.2.isSome) (.push (.inl .rev) (fun v => v.2.getD false) (jump M .count))
        (jump M .move)
  | .inr _ => .pop (.inl .rev) (fun v o => (v.1,o)) <| match mode with
    | .retain => .branch (·.2.isSome)
        (.push (.inl .inp) (fun v => v.2.getD false) (.push (.inl .inp) (fun _ => true) (jump M .move)))
        (halt M)
    | .iterate => .branch (·.2.isSome)
        (.push (.inr M.k₀) (fun v => ei.symm (v.2.getD false)) (jump M .move)) (restart M)

abbrev transition (mode : Mode) := TM2.step (program M ei eo mode)

def retaining : FinTM2 :=
  { Record.machine M ei eo with m := program M ei eo .retain }

def repeating : FinTM2 :=
  { PrefixVerifier.Machine.tm M ei with
    k₀ := .inr M.k₀
    main := .inl M.main
    Γk₀Fin := M.Γk₀Fin
    m := program M ei eo .iterate }

def empty : Store M := fun _ => []
def input (bs : Word) : Store M := Function.update (empty M) M.k₀ (bs.map ei.symm)
def output (bs : Word) : Store M := Function.update (empty M) M.k₁ (bs.map eo.symm)
def phase (p : Phase) (i a : Word) (s : Store M) : Config M :=
  ⟨some (.inr p),(M.initialState,none),mem M i a [] s⟩
def during (saved : Word) (c : M.Cfg) : Config M :=
  ⟨some (c.l.elim (.inr .cert) Sum.inl),(c.var,none),mem M saved [] [] c.stk⟩
def entry (saved data : Word) : Config M :=
  ⟨some (.inl M.main),(M.initialState,none),mem M saved [] [] (input M ei data)⟩
def stopped (i : Word) (s : Store M) : Config M :=
  ⟨none,(M.initialState,none),mem M i [] [] s⟩

variable {M ei eo}
theorem front (m : Mode) (p : Phase) (i a : Word) (s : Store M) :
    transition M ei eo m (phase M p i a s) =
      some (TM2.stepAux (program M ei eo m (.inr p)) (M.initialState,none) (mem M i a [] s)) := rfl

theorem simulate (mode : Mode) (w : Word) (a b : M.Cfg) (h : M.step a = some b) :
    transition M ei eo mode (during M w a) = some (during M w b) := by
  rcases a with ⟨_ | l,v,s⟩
  · cases h
  · change some (TM2.stepAux (M.m l) v s) = some b at h
    cases h
    exact congrArg some (Record.call_aux (ei := ei) (eo := eo) (M.m l) v s w)

theorem output_eq (bs : Word) : output M eo bs = (haltList M (bs.map eo.symm)).stk := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [output,haltList]
  · simp [output,empty,haltList,h,Function.update_of_ne]

theorem invoke {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (m : TM2ComputableInPolyTime ea eb f) (mode : Mode) (saved : Word) (x : A) :
    Run (transition m.tm m.inputAlphabet m.outputAlphabet mode)
      (entry m.tm m.inputAlphabet saved (ea x))
      (phase m.tm .cert saved [] (output m.tm m.outputAlphabet (eb (f x)))) (m.time.eval (ea x).length) := by
  obtain ⟨⟨n,hn⟩,ht⟩ := m.outputsFun x
  have h := TM2Composition.iter_sim (during m.tm saved)
    (simulate (ei := m.inputAlphabet) (eo := m.outputAlphabet) mode saved) _ _ _ hn
  refine ⟨n,ht,?_⟩
  have hi : input m.tm m.inputAlphabet (ea x) = (initList m.tm ((ea x).map m.inputAlphabet.symm)).stk :=
    TM2Composition.update_nil_eq_initList _ _
  simp only [entry,hi,output_eq]
  exact h

theorem drain (mode : Mode) (i bs a : Word) :
    Run (transition M ei eo mode) (phase M .count i a (output M eo bs))
      (phase M .move i (bs.reverse ++ a) (empty M)) (bs.length+1) := by
  induction bs generalizing a with
  | nil =>
    apply Run.one; rw [front]
    have clear : Function.update (empty M) M.k₁ [] = empty M :=
      Function.update_eq_self M.k₁ (empty M)
    have blank : empty M M.k₁ = [] := rfl
    simp [program,TM2.stepAux,output,jump,phase,clear,blank]
  | cons b t ih =>
    have one : Run (transition M ei eo mode) (phase M .count i a (output M eo (b::t)))
        (phase M .count i (b::a) (output M eo t)) 1 := by
      apply Run.one; rw [front]; simp [program,TM2.stepAux,output,jump,phase]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using one.trans (ih (b::a))

def payload (w : Word) := w.flatMap (fun b => [true,b])
theorem delimit_payload (w : Word) : BitstringEncoding.delimit w = payload w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [BitstringEncoding.delimit,ih,payload]

theorem packBack (a i : Word) :
    Run (transition M ei eo .retain) (phase M .move i a (empty M))
      (stopped M (payload a.reverse ++ i) (empty M)) (a.length+1) := by
  induction a generalizing i with
  | nil => apply Run.one; rw [front]; simp [program,TM2.stepAux,halt,stopped,payload]
  | cons b t ih =>
    have one : Run (transition M ei eo .retain) (phase M .move i (b::t) (empty M))
        (phase M .move (true::b::i) t (empty M)) 1 := by
      apply Run.one; rw [front]; simp [program,TM2.stepAux,jump,phase]
    simpa [List.reverse_cons,payload,List.append_assoc,Nat.add_comm] using one.trans (ih (true::b::i))

theorem reload (a : Word) (s : Store M) :
    Run (transition M ei eo .iterate) (phase M .move [] a s)
      (⟨some (.inl M.main),(M.initialState,none),mem M [] [] []
        (Function.update s M.k₀ ((a.map ei.symm).reverse ++ s M.k₀))⟩ : Config M) (a.length+1) := by
  induction a generalizing s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front]; simp [program,restart,TM2.stepAux]
  | cons b t ih =>
    have one : Run (transition M ei eo .iterate) (phase M .move [] (b::t) s)
        (phase M .move [] t (Function.update s M.k₀ (ei.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front]; simp [program,TM2.stepAux,jump,phase]
    have h := one.trans (ih _)
    simp only [Function.update_self,Function.update_idem] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h

theorem again (bs : Word) : Run (transition M ei eo .iterate)
    (phase M .cert [] [] (output M eo (true::bs))) (entry M ei [] bs) (2*bs.length+3) := by
  have one : Run (transition M ei eo .iterate) (phase M .cert [] [] (output M eo (true::bs)))
      (phase M .count [] [] (output M eo bs)) 1 := by
    apply Run.one; rw [front]; simp [program,TM2.stepAux,output,phase,jump]
  have h := (one.trans (drain .iterate [] bs [])).trans
    (by simpa only [List.append_nil] using (reload (ei := ei) (eo := eo) bs.reverse (empty M)))
  simpa [entry,input,empty,List.map_reverse,Nat.mul_add,Nat.two_mul,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using h

theorem finish (bs : Word) : Run (transition M ei eo .iterate)
    (phase M .cert [] [] (output M eo (false::bs))) (stopped M [] (output M eo bs)) 1 := by
  apply Run.one; rw [front]; simp [program,TM2.stepAux,output,halt,stopped]

theorem pack (w bs : Word) : Run (transition M ei eo .retain)
    (phase M .cert w [] (output M eo bs)) (stopped M (BitstringEncoding.delimit bs ++ w) (empty M))
    (2*bs.length+3) := by
  have one : Run (transition M ei eo .retain) (phase M .cert w [] (output M eo bs))
      (phase M .count (false::w) [] (output M eo bs)) 1 := by
    apply Run.one; rw [front]; simp [program,TM2.stepAux,jump,phase]
  have h := (one.trans (drain .retain (false::w) bs [])).trans
    (by simpa only [List.append_nil] using (packBack (M := M) (ei := ei) (eo := eo) bs.reverse (false::w)))
  simpa [delimit_payload,List.append_assoc,Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction.Iteration
open Turing PrefixVerifier.Machine Local

variable {M : FinTM2} {ei : M.Γ M.k₀ ≃ Bool} {eo : M.Γ M.k₁ ≃ Bool}

private theorem copyInput (w a : Word) (s : Store M) :
    Run (transition M ei eo .retain) (phase M .first w a s)
      (phase M .second [] (w.reverse ++ a) s) (w.length+1) := by
  induction w generalizing a with
  | nil => apply Run.one; rw [front]; simp [program,Record.program,jump,TM2.stepAux,phase]
  | cons b w ih =>
    have one : Run (transition M ei eo .retain) (phase M .first (b::w) a s)
        (phase M .first w (b::a) s) 1 := by
      apply Run.one; rw [front]; simp [program,Record.program,jump,TM2.stepAux,phase]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using one.trans (ih (b::a))

private theorem restoreCopies (a i : Word) (s : Store M) :
    Run (transition M ei eo .retain) (phase M .second i a s)
      (⟨some (.inl M.main),(M.initialState,none),mem M (a.reverse ++ i) [] []
        (Function.update s M.k₀ ((a.map ei.symm).reverse ++ s M.k₀))⟩ : Config M) (a.length+1) := by
  induction a generalizing i s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front]; simp [program,Record.program,TM2.stepAux]
  | cons b t ih =>
    have one : Run (transition M ei eo .retain) (phase M .second i (b::t) s)
        (phase M .second (b::i) t (Function.update s M.k₀ (ei.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front]; simp [program,Record.program,jump,TM2.stepAux,phase]
    have h := one.trans (ih (b::i) _)
    simp only [Function.update_self,Function.update_idem] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h

private theorem prepareSaved (w : Word) : Run (transition M ei eo .retain)
    (phase M .first w [] (empty M)) (entry M ei w w) (2*w.length+2) := by
  have cp := copyInput (ei := ei) (eo := eo) w [] (empty M)
  have rs := restoreCopies (ei := ei) (eo := eo) w.reverse [] (empty M)
  simp only [List.append_nil,List.reverse_reverse,List.map_reverse,List.length_reverse] at cp rs
  simpa [entry,input,empty,Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cp.trans rs

def savedEncoding {A B : Type} (ea : A → Word) (eb : B → Word) (z : B × A) :=
  BitstringEncoding.delimit (eb z.1) ++ ea z.2

/-- Pair the computed word with the original input using a self-delimited first field. -/
theorem retain {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B} (hf : Poly ea eb f) :
    Poly ea (savedEncoding ea eb) (fun x => (f x,x)) := by
  obtain ⟨m⟩ := hf
  let machine := retaining m.tm m.inputAlphabet m.outputAlphabet
  let time := 2*Polynomial.X + 5 + m.time + 2*TM2Composition.midPoly m
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := time, outputsFun := fun x => ?_ }⟩
  let w := ea x
  let result := eb (f x)
  have hi : initList machine w = phase m.tm .first w [] (empty m.tm) := by
    simp only [initList,phase]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl
  have he : haltList machine (BitstringEncoding.delimit result ++ w) =
      stopped m.tm (BitstringEncoding.delimit result ++ w) (empty m.tm) := by
    simp only [haltList,stopped]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl
  have run := ((prepareSaved (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) w).trans
    (invoke m .retain w x)).trans (pack w result)
  have len : result.length ≤ (TM2Composition.midPoly m).eval w.length := by
    obtain ⟨⟨t,ht⟩,hle⟩ := m.outputsFun x
    change (flip bind m.tm.step)^[t] (some (initList m.tm (w.map m.inputAlphabet.symm))) =
      some (haltList m.tm (result.map m.outputAlphabet.symm)) at ht
    have size := TM2Composition.length_iter m.tm m.tm.k₁ t _ _ ht
    rw [TM2Composition.haltList_stk_self,List.length_map] at size
    have initial := TM2Composition.initList_stk_length_le m.tm (w.map m.inputAlphabet.symm) m.tm.k₁
    rw [List.length_map] at initial
    apply size.trans
    simpa [TM2Composition.midPoly] using (Nat.add_le_add initial (Nat.mul_le_mul_left _ hle))
  apply Classical.choice
  change Nonempty (TM2OutputsInTime machine (List.map id w)
    (some (List.map id (BitstringEncoding.delimit result ++ w))) (time.eval w.length))
  erw [List.map_id,List.map_id]
  obtain ⟨t,ht,ht'⟩ := run
  refine ⟨⟨⟨t,?_⟩,?_⟩⟩
  · change (flip bind machine.step)^[t] (some (initList machine w)) =
      some (haltList machine (BitstringEncoding.delimit result ++ w))
    rw [hi,he]
    exact ht'
  · change t ≤ 2*w.length + 2 + m.time.eval w.length + (2*result.length+3) at ht
    simp [time]; omega

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction.Iteration
open Local PrefixVerifier ComplexityTheory

abbrev Cursor := Word × Word × Word

def pairCode (z : Word × Word) := frame z.1 (encode z.2)
def cursorCode (z : Cursor) := frame z.1 (frame z.2.1 (encode z.2.2))
def arguments (z : Cursor) : Cursor := (z.2.1,z.1,z.2.2.tail)
def advance (step : Loop.Update) (z : Cursor) : Word :=
  match z.2.2 with
  | [] => false :: encode z.1
  | _ :: t => true :: cursorCode (step (z.2.1,z.1,t),z.2.1,t)

def chunkRule (bits : Bool → Word) (last : Word) : Rule := ⟨bits,bits,fun _ => last⟩
def dropRule := chunkRule (fun _ => []) []
def framed := chunkRule fieldBit [false]
def plain := chunkRule singleBit []
def tailRule : Rule := ⟨fun _ => [],singleBit,fun _ => []⟩

private theorem seen (r : Rule) (s : Word) :
    r.render true s = s.flatMap r.more ++ r.close true := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [Rule.render,Rule.chunk,ih,List.append_assoc]

private theorem chunks (bits : Bool → Word) (last s : Word) :
    (chunkRule bits last).render false s = s.flatMap bits ++ last := by
  cases s with
  | nil => rfl
  | cons b s => simp [Rule.render,Rule.chunk,chunkRule,seen,List.append_assoc]

private theorem dropRule_r (s : Word) : dropRule.render false s = [] := by
  rw [dropRule,chunks]
  induction s with
  | nil => rfl
  | cons b s ih => exact ih

private theorem plain_r (s : Word) : plain.render false s = encode s := by
  rw [plain,chunks,List.append_nil]
  induction s with
  | nil => rfl
  | cons b s ih => simp [encode_cons,ih]

private theorem frame_r (s rest : Word) : framed.render false s ++ rest = frame s rest := by
  rw [framed,chunks]
  induction s with
  | nil => rfl
  | cons b s ih => simpa [frame_cons,List.append_assoc] using congrArg (fieldBit b ++ ·) ih

private theorem tail_r (s : Word) : tailRule.render false s = encode s.tail := by
  cases s with
  | nil => rfl
  | cons b t =>
    have h := plain_r t
    rw [plain,chunks] at h
    simpa [Rule.render,Rule.chunk,tailRule,seen] using h

private def projectInput := field dropRule (field plain (terminal dropRule))
private def formatArgs := field framed (field framed (field dropRule (terminal tailRule)))
private def liveRule : Rule := ⟨fun _ => [],fun _ => [],fun seen => [seen]⟩
private def lookFuel := field dropRule (field dropRule (field dropRule (terminal liveRule)))

private theorem isLive (s : Word) : liveRule.render false s = [!s.isEmpty] := by
  cases s with
  | nil => rfl
  | cons b t =>
    have h := dropRule_r t
    rw [dropRule,chunks,List.append_nil] at h
    simp [Rule.render,Rule.chunk,liveRule,seen,h]

private def yesRule : Rule :=
  ⟨fun b => true :: fieldBit b,fieldBit,fun seen => if seen then [false] else [true,false]⟩

private theorem yes_r (s r : Word) : yesRule.render false s ++ r = true :: frame s r := by
  cases s with
  | nil => rfl
  | cons b t =>
    have h := frame_r t r
    rw [framed,chunks] at h
    simpa [Rule.render,Rule.chunk,yesRule,seen,frame_cons,List.append_assoc] using
      congrArg (fun w => true :: (fieldBit b ++ w)) h

private def yesScan := field yesRule (field dropRule (field framed (terminal tailRule)))
private def noScan := field (chunkRule (fun _ => []) [false]) (field plain (field dropRule (terminal dropRule)))

private theorem projectPoly : Poly cursorCode encode (fun z => z.2.1) := by
  apply projectInput.polynomial
  rintro ⟨s,x,f⟩
  change projectInput.output (frame s (frame x (encode f))) = _
  rw [projectInput,field_output,field_output,terminal_output,dropRule_r,dropRule_r,plain_r]; simp

private theorem argPoly : Poly cursorCode cursorCode arguments := by
  have hp := retain projectPoly
  have second : Poly (savedEncoding cursorCode encode) cursorCode
      (fun z : Word × Cursor => (z.1,z.2.1,z.2.2.2.tail)) := by
    apply formatArgs.polynomial
    rintro ⟨x',s,x,f⟩
    change formatArgs.output (frame x' (frame s (frame x (encode f)))) =
      frame x' (frame s (encode f.tail))
    rw [formatArgs,field_output,field_output,field_output,terminal_output,dropRule_r,List.nil_append,
      tail_r,frame_r,frame_r]
  exact compose hp second

private theorem fuelPoly : Poly (savedEncoding cursorCode encode) bit
    (fun z : Word × Cursor => !z.2.2.2.isEmpty) := by
  apply lookFuel.polynomial
  rintro ⟨s',s,x,f⟩
  change lookFuel.output (frame s' (frame s (frame x (encode f)))) = [!f.isEmpty]
  rw [lookFuel,field_output,field_output,field_output,terminal_output,dropRule_r,dropRule_r,dropRule_r,isLive]
  simp

private def choose (z : Bool × Word × Cursor) : Word :=
  let (live,s',s,x,f) := z
  if live then true :: cursorCode (s',x,f.tail) else false :: encode s

private theorem choosePoly : Poly (tagged (savedEncoding cursorCode encode)) id choose := by
  apply (branch yesScan noScan).polynomial
  rintro ⟨b,s',s,x,f⟩
  change (branch yesScan noScan).output (b :: frame s' (frame s (frame x (encode f)))) = _
  rw [branch_run]
  cases b with
  | false =>
    have skip := dropRule_r s'
    rw [dropRule,chunks,List.append_nil] at skip
    simp only [Bool.false_eq_true,if_false,noScan,field_output,terminal_output,dropRule_r,plain_r,
      chunks,skip,List.nil_append,List.append_nil]
    rfl
  | true =>
    simp only [if_true,yesScan,field_output,terminal_output,dropRule_r,List.nil_append,tail_r,frame_r,yes_r]
    rfl

theorem advancePoly (step : Loop.Update) (hs : IsPolyTime step) :
    Poly cursorCode id (advance step) := by
  have hp : Poly cursorCode encode step := hs
  have combined := compose (compose (retain (compose argPoly hp)) (Record.polynomial fuelPoly)) choosePoly
  let built := fun z : Cursor => choose (!z.2.2.isEmpty,step (arguments z),z)
  have he : built = advance step := by
    funext ⟨s,x,f⟩; cases f <;> rfl
  rw [← he]; exact combined

theorem beginPoly (init : Word × Word → Word) (h : IsPolyTime init) :
    Poly pairCode cursorCode (fun z => (init z,z)) :=
  retain (show Poly pairCode encode init from h)

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction.Iteration
open Turing PrefixVerifier PrefixVerifier.Machine Local ComplexityTheory

private theorem encoded_length (s : Word) : (encode s).length = 3*s.length := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    rw [encode_cons,List.length_append,ih]
    change 3+3*t.length = 3*(t.length+1)
    omega

theorem cursor_length (s x f : Word) :
    (cursorCode (s,x,f)).length = 6*s.length+6*x.length+3*f.length+2 := by
  simp only [cursorCode,frame,List.length_append,BitstringEncoding.length_delimit,encoded_length]
  omega

/-- The encoding charges six bits per state bit and three per fuel bit. Charging six
for both gives a quantity that cannot increase when one fuel bit is consumed. -/
def weight (s x f : Word) := 6*s.length + 6*x.length + 6*f.length + 2

private theorem fits (s x f : Word) : (cursorCode (s,x,f)).length ≤ weight s x f := by
  rw [cursor_length]; unfold weight; omega

private theorem fullRun (step : Loop.Update) (grow : ∀ x s f, (step (x,s,f)).length ≤ s.length+1)
    (m : TM2ComputableInPolyTime cursorCode id (advance step)) (x s f : Word)
    (k : Nat) (within : weight s x f ≤ k) :
    Run (transition m.tm m.inputAlphabet m.outputAlphabet .iterate)
      (entry m.tm m.inputAlphabet [] (cursorCode (s,x,f)))
      (stopped m.tm [] (output m.tm m.outputAlphabet (encode (Loop.run step x f s))))
      ((f.length+1)*(m.time.eval k+2*k+3)) := by
  induction f generalizing s with
  | nil =>
    have call := invoke m .iterate [] (s,x,[])
    have stop := finish (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) (encode s)
    have cost := TM2Composition.eval_mono m.time ((fits s x []).trans within)
    exact (call.trans stop).mono (by simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; omega)
  | cons b f ih =>
    let next := step (x,s,f)
    have remaining : weight next x f ≤ k := by
      have h := grow x s f
      dsimp only [weight,List.length_cons] at within ⊢
      dsimp only [next]; omega
    have cost := TM2Composition.eval_mono m.time ((fits s x (b::f)).trans within)
    have size := (fits next x f).trans remaining
    have call := invoke m .iterate [] (s,x,b::f)
    have cycle := again (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet)
      (cursorCode (next,x,f))
    have h := (call.trans cycle).mono (show m.time.eval (cursorCode (s,x,b::f)).length +
        (2*(cursorCode (next,x,f)).length+3) ≤ m.time.eval k+2*k+3 by omega)
    have rest := ih next remaining
    apply (h.trans rest).mono
    let c := m.time.eval k+2*k+3
    change c + (f.length+1)*c ≤ (f.length+1+1)*c
    rw [Nat.succ_mul (f.length+1) c, Nat.add_comm]

private theorem startup (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool) (w : Word) :
    initList (repeating M ei eo) (w.map ei.symm) = entry M ei [] w := by
  have h₀ : (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) = mem M [] [] [] (empty M) := by
    funext k; rcases k with (_|_|_) | k <;> rfl
  have hi := (TM2Composition.update_nil_eq_initList (repeating M ei eo) (w.map ei.symm)).symm
  change (initList (repeating M ei eo) (w.map ei.symm)).stk =
      Function.update (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) (.inr M.k₀) (w.map ei.symm) at hi
  rw [h₀,upd_old] at hi
  exact congrArg (fun a => (⟨some (.inl M.main),(M.initialState,none),a⟩ : Config M)) hi

private theorem shutdown (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool) (w : Word) :
    haltList (repeating M ei eo) (w.map eo.symm) = stopped M [] (output M eo w) := by
  have h₀ : (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) = mem M [] [] [] (empty M) := by
    funext k; rcases k with (_|_|_) | k <;> rfl
  have ho := (output_eq (M := repeating M ei eo) (eo := eo) w).symm
  change (haltList (repeating M ei eo) (w.map eo.symm)).stk =
      Function.update (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) (.inr M.k₁) (w.map eo.symm) at ho
  rw [h₀,upd_old] at ho
  exact congrArg (fun a => (⟨none,(M.initialState,none),a⟩ : Config M)) ho

/-- The loop accepts an arbitrary initial state. Its encoded length is already part
of the input to this machine. -/
theorem runPoly (step : Loop.Update) (hs : IsPolyTime step)
    (grow : ∀ x s f, (step (x,s,f)).length ≤ s.length+1) :
    Poly cursorCode encode (fun z => Loop.run step z.2.1 z.2.2 z.1) := by
  obtain ⟨m⟩ := advancePoly step hs
  let scale : Polynomial Nat := 2*Polynomial.X
  let cost := (Polynomial.X+1)*(m.time.comp scale + 2*scale + 3)
  let machine := repeating m.tm m.inputAlphabet m.outputAlphabet
  refine ⟨{ tm := machine, inputAlphabet := m.inputAlphabet, outputAlphabet := m.outputAlphabet,
            time := cost, outputsFun := ?_ }⟩
  rintro ⟨s,x,f⟩
  let n := (cursorCode (s,x,f)).length
  have initBound : weight s x f ≤ 2*n := by dsimp [weight,n]; rw [cursor_length]; omega
  have count : f.length ≤ n := by dsimp [n]; rw [cursor_length]; omega
  apply Classical.choice
  obtain ⟨t,ht,he⟩ := fullRun step grow m x s f (2*n) initBound
  refine ⟨⟨⟨t,?_⟩,?_⟩⟩
  · change (flip bind machine.step)^[t] (some (initList machine ((cursorCode (s,x,f)).map m.inputAlphabet.symm))) =
      some (haltList machine ((encode (Loop.run step x f s)).map m.outputAlphabet.symm))
    dsimp only [machine]
    rw [startup,shutdown]
    exact he
  · change t ≤ cost.eval n
    apply ht.trans
    simpa [cost,scale] using Nat.mul_le_mul_right (m.time.eval (2*n)+2*(2*n)+3) (Nat.succ_le_succ count)

theorem unaryIteration : Loop.UnaryIteration := by
  intro init step hi hs _ grow
  exact compose (beginPoly init hi) (runPoly step hs grow)

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction
open ComplexityTheory

theorem boundedWitnessSearch :
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ R : Verifier, IsPolyTime R →
      ∃ find : Word × Word → Word, IsPolyTime find ∧ ∀ x budget : Word,
        (find (x,budget) = [] ↔ ¬ ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true) ∧
        (find (x,budget) ≠ [] → ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true ∧
          find (x,budget) = true :: w) :=
  boundedSearch_of_local_and_iteration Local.localOperations Iteration.unaryIteration

end BoundedWitnessReduction

/-
Generic FinTM2 polynomial-time combinators, ported from existing public code.

Original source:
  lefttosolve2/open-math-agents
  proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean
Source commit: e708192ed7a670a5a362942a33eaa3a03a850bab
Source SHA-256: 6ff710bfefe55ea6ddffb34bbc4e71457c6ee8c2e50ca18d53e0e247ab702fa5
Source license: Apache License 2.0, as distributed by the source repository.

This module retains the original PolyTimeSqrtH4Proof namespace and copies the
complete generic prefix (original lines 10 through 4108). The only changes to
that prefix are making ten encoding helper lemmas public. The reduction import
is replaced with the exact pinned complexity definitions and specific Mathlib
imports. The original machine constructions and proofs are retained.

Dependency pins: formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53;
Lean 4.33.1. This library contributes reusable infrastructure, not a proof of
P = NP or P ≠ NP.
-/


namespace PolyTimeSqrtH4Proof

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)

private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]

/- ### 1. Composition `x ↦ g (f x)` -/

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 2. Pairing with identity `x ↦ (x, f x)` -/

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ

private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 3. `Prod.fst` and `dropFirst : ((x, u), v) ↦ (u, v)` -/

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)

private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))

private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst

/- ### 4. Basic encoding lemmas, `snd`, `const`, `ite`, `singleton`, `append` -/

private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt

private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse

private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select

private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool

private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ

private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks

private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)

private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt

private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩

private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)

@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other

@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs

private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega

private lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm

private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys

private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))

private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]

theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/- #### 6d. `listSum`, `listLength`, unary `pow2`, and binary-search `Nat.sqrt` -/

end PolyTimeSqrtH4Proof

/- Polynomial-time changes of encoding and an equality verifier for finite words. -/

namespace OneWaySeparation
open ComplexityTheory Turing Computability BoundedWitnessReduction
open BoundedWitnessReduction.PrefixVerifier BoundedWitnessReduction.Local
open PolyTimeSqrtH4Proof

abbrev W := List Bool

private def copyRule (suffix : W) : Rule := ⟨fun b => [b], fun b => [b], fun _ => suffix⟩

private theorem copy_render (suffix w : W) (seen : Bool) :
    (copyRule suffix).render seen w = w ++ suffix := by
  induction w generalizing seen with
  | nil => rfl
  | cons b t ih => cases seen <;> simpa [Rule.render, Rule.chunk, copyRule] using congrArg (b :: ·) (ih true)

private def toCanonical : Scanner where
  Q := Unit
  initial := ()
  read := fun _ b => ((), singleBit b)
  finish := fun _ => []

private theorem toCanonical_correct (w : W) : toCanonical.output w = encode w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (singleBit b ++ ·) ih

theorem rawEncode : Poly (id : W → W) encode id :=
  toCanonical.polynomial toCanonical_correct

theorem rawDecode : Poly encode id (id : W → W) := by
  apply (terminal (copyRule [])).polynomial
  intro w
  change (terminal (copyRule [])).output (encode w) = w
  rw [terminal_output, copy_render, List.append_nil]

def untag := List.tail (α := Bool)

private def dropRule : Rule := ⟨fun _ => [], fun b => [b], fun _ => []⟩

private theorem drop_render (w : W) :
    dropRule.render true w = w := by
  induction w with
  | nil => rfl
  | cons b t ih => exact congrArg (b :: ·) ih

theorem untagRaw : Poly encode id untag := by
  apply (terminal dropRule).polynomial
  intro w
  change (terminal dropRule).output (encode w) = w.tail
  rw [terminal_output]
  cases w with
  | nil => rfl
  | cons b t => exact drop_render t

theorem canonical_of_raw {f : W → W} (h : Poly id id f) : IsPolyTime f := by
  have first := compose rawDecode h
  have last := compose first rawEncode
  exact last

private def toPos : W → PosNum
  | [] => .one
  | false :: w => .bit0 (toPos w)
  | true :: w => .bit1 (toPos w)

private def key (w : W) : ℕ := (Num.pos (toPos w) : ℕ)

private theorem key_bits (w : W) : BitstringEncoding.bitEncode (key w) = w ++ [true] := by
  change encodeNum (((Num.pos (toPos w) : ℕ) : Num)) = _
  rw [Num.of_to_nat]
  change encodePosNum (toPos w) = _
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> exact congrArg (_ :: ·) ih

private theorem key_injective : Function.Injective key := by
  intro x y h
  have eq := congrArg (BitstringEncoding.bitEncode (α := ℕ)) h
  rw [key_bits, key_bits] at eq
  exact List.append_cancel_right eq

private theorem key_poly : IsPolyTime key := by
  apply (terminal (copyRule [true])).polynomial (ea := encode) (eb := BitstringEncoding.bitEncode)
  intro w
  change (terminal (copyRule [true])).output (encode w) = BitstringEncoding.bitEncode (key w)
  rw [terminal_output, copy_render, key_bits]

private theorem eqNat_poly : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  let a := fun p : ℕ × ℕ => decide (p.1 ≤ p.2)
  let b := fun p : ℕ × ℕ => decide (p.2 ≤ p.1)
  have ha : IsPolyTime a := isPolyTime_leNat
  have hb : IsPolyTime b := isPolyTime_comp (f := fun p : ℕ × ℕ => (p.2,p.1))
    (g := a) (isPolyTime_pair isPolyTime_snd isPolyTime_fst) ha
  have h := isPolyTime_ite ha hb (isPolyTime_const false)
  have eq : (fun p => if a p then b p else false) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨u,v⟩
    have ab : u = v ↔ u ≤ v ∧ v ≤ u := le_antisymm_iff
    by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u <;> simp [a,b,ab,h1,h2]
  exact eq ▸ h

def verifies (f : W → W) (p : W × W) := decide (p.1 = f p.2)

theorem verifies_poly {f : W → W} (hf : IsPolyTime f) : IsPolyTime (verifies f) := by
  let l := fun p : W × W => key p.1
  let r := fun p : W × W => key (f p.2)
  have hl : IsPolyTime l := isPolyTime_comp (f := Prod.fst) (g := key) isPolyTime_fst key_poly
  have hr : IsPolyTime r := isPolyTime_comp (f := fun p : W × W => f p.2) (g := key)
    (isPolyTime_comp (f := Prod.snd) (g := f) isPolyTime_snd hf) key_poly
  have h := isPolyTime_comp (f := fun z => (l z,r z)) (g := fun p : ℕ × ℕ => decide (p.1 = p.2))
    (isPolyTime_pair hl hr) eqNat_poly
  change IsPolyTime (fun p : W × W => decide (p.1 = f p.2))
  simpa only [l, r, key_injective.eq_iff] using h

end OneWaySeparation

/- Convert the one-way-function experiment input to the canonical search arguments. -/

namespace OneWaySeparation.Input
open Turing BoundedWitnessReduction BoundedWitnessReduction.PrefixVerifier
open BoundedWitnessReduction.PrefixVerifier.Machine (Run)

abbrev Arg := ℕ × List Bool × List Bool

def inputCode (p : Arg) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def args (p : Arg) : Word × Word := (List.replicate p.1 false, p.2.1)

inductive Tape | input | rev | out deriving DecidableEq
inductive Stage | budget | image | coins deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.rev,.out}, by rintro (_|_|_) <;> simp⟩
instance : Fintype Stage := ⟨{.budget,.image,.coins}, by rintro (_|_|_) <;> simp⟩

abbrev alph : Tape → Type | .input => Option Bool | .rev | .out => Bool

def transition : Stage → Option Bool → Stage × Word
  | .budget, none => (.image,[false])
  | .budget, some _ => (.budget,fieldBit false)
  | .image, none => (.coins,[])
  | .image, some b => (.image,singleBit b)
  | .coins, _ => (.coins,[])

def scan : Stage → List (Option Bool) → Word
  | _, [] => []
  | q, a::t => (transition q a).2 ++ scan (transition q a).1 t

private theorem coins_ok (w : Word) : scan .coins (w.map some) = [] := by
  induction w with
  | nil => rfl
  | cons b t ih => exact ih

private theorem image_ok (w r : Word) :
    scan .image (w.map some ++ none :: r.map some) = encode w := by
  induction w with
  | nil => exact coins_ok r
  | cons b t ih => exact congrArg (singleBit b ++ ·) ih

private theorem budget_ok (n : ℕ) (w r : Word) :
    scan .budget (List.replicate n (some true) ++ none :: (w.map some ++ none :: r.map some)) =
      frame (List.replicate n false) (encode w) := by
  induction n with
  | zero => exact congrArg (false :: ·) (image_ok w r)
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, scan, transition, frame_cons]
      using congrArg (fieldBit false ++ ·) ih

theorem scan_correct (p : Arg) :
    scan .budget (inputCode p) = BitstringEncoding.bitEncode (args p) := by
  rcases p with ⟨n,w,r⟩
  change scan .budget (inputCode (n,w,r)) = frame (List.replicate n false) (encode w)
  simpa only [inputCode, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using budget_ok n w r

private theorem chunk_le (q : Stage) (a : Option Bool) : (transition q a).2.length ≤ 6 := by
  cases q <;> rcases a with _ | (_ | _) <;> decide

private theorem size_le (q : Stage) (w : List (Option Bool)) : (scan q w).length ≤ 6*w.length := by
  induction w generalizing q with
  | nil => simp [scan]
  | cons a t ih =>
    simp only [scan, List.length_append, List.length_cons, Nat.mul_succ]
    have := chunk_le q a
    have := ih (transition q a).1
    omega

abbrev Stmt := TM2.Stmt alph (Option Stage) (Option (Option Bool))
def emit (bits : Word) (cont : Stmt) : Stmt := bits.foldr (fun b k => .push .rev (fun _ => b) k) cont
def act (q : Stage) (a : Option Bool) : Stmt :=
  emit (transition q a).2 (.goto fun _ => some (transition q a).1)

def prog : Option Stage → Stmt
  | some q => .pop .input (fun _ v => v) <| .branch Option.isSome
      (.branch (fun v => v.join.isSome)
        (.branch (fun v => v.join.getD false) (act q (some true)) (act q (some false)))
        (act q none))
      (.goto fun _ => none)
  | none => .pop .rev (fun _ o => o.map some) <| .branch Option.isSome
      (.push .out (fun o => o.join.getD false) (.goto fun _ => none))
      (.load (fun _ => none) .halt)

def tm : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ := alph
  Λ := Option Stage
  main := some .budget
  σ := Option (Option Bool)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := prog

def mem (i : List (Option Bool)) (r o : Word) : (k : Tape) → List (alph k)
  | .input => i | .rev => r | .out => o

@[simp] private theorem read_i (i : List (Option Bool)) (r o : Word) : mem i r o .input = i := rfl
@[simp] private theorem read_r (i : List (Option Bool)) (r o : Word) : mem i r o .rev = r := rfl
@[simp] private theorem read_o (i : List (Option Bool)) (r o : Word) : mem i r o .out = o := rfl
@[simp] private theorem put_i (i j : List (Option Bool)) (r o : Word) :
    Function.update (mem i r o) .input j = mem j r o := by funext k; cases k <;> rfl
@[simp] private theorem put_r (i : List (Option Bool)) (r o r' : Word) :
    Function.update (mem i r o) .rev r' = mem i r' o := by funext k; cases k <;> rfl
@[simp] private theorem put_o (i : List (Option Bool)) (r o o' : Word) :
    Function.update (mem i r o) .out o' = mem i r o' := by funext k; cases k <;> rfl

def cfg (q : Option (Option Stage)) (v : Option (Option Bool)) (i : List (Option Bool))
    (r o : Word) : tm.Cfg := ⟨q,v,mem i r o⟩

private theorem emit_eval (w : Word) (cont : Stmt) (v : Option (Option Bool))
    (i : List (Option Bool)) (r o : Word) :
    TM2.stepAux (emit w cont) v (mem i r o) = TM2.stepAux cont v (mem i (w.reverse ++ r) o) := by
  induction w generalizing r with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push .rev (fun _ => b) (emit t cont)) _ _ = _
    simp [TM2.stepAux, ih, List.reverse_cons, List.append_assoc]

private theorem read_run (q : Stage) (i : List (Option Bool)) (a : Word) (v : Option (Option Bool)) :
    Run tm.step (cfg (some (some q)) v i a []) (cfg (some none) none [] ((scan q i).reverse ++ a) [])
      (i.length+1) := by
  induction i generalizing q a v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog (some q)) v (mem [] a [])) = _
    simp [prog, TM2.stepAux, scan, cfg]; rfl
  | cons b t ih =>
    have one : Run tm.step (cfg (some (some q)) v (b::t) a [])
        (cfg (some (some (transition q b).1)) (some b) t ((transition q b).2.reverse ++ a) []) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog (some q)) v (mem (b::t) a [])) = _
      cases b with
      | none => simp [prog, act, TM2.stepAux, emit_eval, cfg]; rfl
      | some b => cases b <;> simp [prog, act, TM2.stepAux, emit_eval, cfg] <;> rfl
    have rest := ih (transition q b).1 ((transition q b).2.reverse ++ a) (some b)
    simpa [scan, List.reverse_append, List.append_assoc, Nat.add_comm] using one.trans rest

private theorem move_run (a o : Word) (v : Option (Option Bool)) :
    Run tm.step (cfg (some none) v [] a o) (cfg none none [] [] (a.reverse ++ o)) (a.length+1) := by
  induction a generalizing o v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog none) v (mem [] [] o)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  | cons b t ih =>
    have one : Run tm.step (cfg (some none) v [] (b::t) o)
        (cfg (some none) (some (some b)) [] t (b::o)) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog none) v (mem [] (b::t) o)) = _
      simp [prog, TM2.stepAux, cfg]; rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using one.trans (ih (b::o) (some (some b)))

noncomputable def convert :
    TM2ComputableInPolyTime inputCode BitstringEncoding.bitEncode args where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 7*Polynomial.X + 2
  outputsFun p := by
    apply Classical.choice
    have init : initList tm (inputCode p) = cfg (some (some .budget)) none (inputCode p) [] [] := by
      apply congrArg (TM2.Cfg.mk (some (some Stage.budget)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have halt (o : Word) : haltList tm o = cfg none none [] [] o := by
      apply congrArg (TM2.Cfg.mk (none : Option (Option Stage)) (none : Option (Option Bool)))
      funext k; cases k <;> rfl
    have h₁ := read_run .budget (inputCode p) [] none
    simp only [List.append_nil] at h₁
    have h₂ := move_run (scan .budget (inputCode p)).reverse [] none
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
    obtain ⟨k,hk,he⟩ := h₁.trans h₂
    refine ⟨⟨⟨k,?_⟩,?_⟩⟩
    · change (flip Bind.bind tm.step)^[k] (some (initList tm ((inputCode p).map id))) =
        some (haltList tm ((BitstringEncoding.bitEncode (args p)).map id))
      erw [List.map_id, List.map_id, init, halt, ← scan_correct p]
      exact he
    · have hlen := size_le .budget (inputCode p)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega

end OneWaySeparation.Input

/- Uniform preimage search in the project's tagged-input machine model. -/

namespace OneWaySeparation
open ComplexityTheory Turing BoundedWitnessReduction
open PolyTimeSqrtH4Proof

theorem invertible_of_collapse : OMA.R_ComplexityTheory_P_ne_NP_R4.H2 := by
  intro decideNP f raw
  obtain ⟨find, hfind, spec⟩ := boundedWitnessSearch decideNP (verifies f)
    (verifies_poly (canonical_of_raw raw))
  let swap := fun p : W × W => (p.2,p.1)
  have hswap : IsPolyTime swap := isPolyTime_pair isPolyTime_snd isPolyTime_fst
  obtain ⟨searched⟩ := isPolyTime_comp (f := swap) (g := find) hswap hfind
  let prep := TM2Composition.compComputable Input.convert searched
  obtain ⟨drop⟩ := untagRaw
  let machine := TM2Composition.compComputable prep drop
  let invert := fun p : Input.Arg => (find (p.2.1, List.replicate p.1 false)).tail
  refine ⟨invert, ⟨machine⟩, ?_⟩
  intro n x
  let word := List.ofFn x
  let budget := List.replicate n false
  have present : ∃ w : W, w.length ≤ budget.length ∧ verifies f (f word,w) = true :=
    ⟨word, by simp [word, budget], by simp [verifies]⟩
  obtain ⟨empty, sound⟩ := spec (f word) budget
  obtain ⟨w, _, accepted, tagged⟩ := sound (fun h => (empty.mp h) present)
  change f (find (f word,budget)).tail = f word
  rw [tagged]
  exact (of_decide_eq_true accepted).symm

end OneWaySeparation

theorem IntegratedResearch.r4_h2 : OMA.R_ComplexityTheory_P_ne_NP_R4.H2 :=
  OneWaySeparation.invertible_of_collapse

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

theorem r2_h1 : OMA.R_ComplexityTheory_P_ne_NP_R2.H1 :=
  BoundedWitnessReduction.boundedWitnessSearch

theorem r1_excluded_by_certificate (h : ProjectedUniformCertificate) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro h2
  exact (OMA.R_ComplexityTheory_P_ne_NP_R1.main r1_h1 h2)
    (PNP_FROM_PROJECTED_CERTIFICATE h)

theorem r2_excluded_by_certificate (h : ProjectedUniformCertificate)
    (h2 : OMA.R_ComplexityTheory_P_ne_NP_R2.H2) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  intro h3
  exact (OMA.R_ComplexityTheory_P_ne_NP_R2.main r2_h1 h2 h3)
    (PNP_FROM_PROJECTED_CERTIFICATE h)

theorem r4_excluded_by_certificate (h : ProjectedUniformCertificate) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  intro h1
  exact (OMA.R_ComplexityTheory_P_ne_NP_R4.main h1 r4_h2)
    (PNP_FROM_PROJECTED_CERTIFICATE h)

theorem connected_separation_routes :
    OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∨
    (OMA.R_ComplexityTheory_P_ne_NP_R2.H2 ∧
      OMA.R_ComplexityTheory_P_ne_NP_R2.H3) ∨
    OMA.R_ComplexityTheory_P_ne_NP_R4.H1 →
    ¬ ProjectedUniformCertificate := by
  intro routes h
  rcases routes with h1 | ⟨h2,h3⟩ | h4
  · exact r1_excluded_by_certificate h h1
  · exact r2_excluded_by_certificate h h2 h3
  · exact r4_excluded_by_certificate h h4

end IntegratedResearch


/- Upstream lefttosolve2/open-math-agents/proofs/ComplexityTheory.P_ne_NP.R2.H2.lean; blob b488a8f4432c008af5b26821312e094f1e7a3561. Original credit and notices preserved. -/

-- Credit: @NotoriousPyro

/-!
One-pass recognition from uniform bounded witness search.
The general FinTM2 combinators reuse the Apache-2.0 Left to Solve proofs
by stochastic-parrot-ftw and contributors in ComplexityTheory.P_eq_BPP.R1
and ComplexityTheory.P_eq_BPP.R1.H2 at 656751016ccd101f2101b6c4e7a788b754f8814c.
-/


namespace OMA.R_ComplexityTheory_P_eq_BPP_R1
open ComplexityTheory BitstringEncoding Turing Computability StateTransition

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- If `f` is computable in polynomial time, then so is `fun p => f p.1`. -/
lemma comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  let tm := M.tm
  let e : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let G : Bool ⊕ tm.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) tm.Γ
  let liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    @TM2.Stmt.rec tm.K tm.Γ tm.Λ tm.σ
      (fun _ => TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool))
      (fun k f _ ih => TM2.Stmt.push (Sum.inr k) (fun v => f v.1) ih)
      (fun k f _ ih => TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun k f _ ih => TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun a _ ih => TM2.Stmt.load (fun v => (a v.1, v.2)) ih)
      (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f v.1) ih₁ ih₂)
      (fun f => TM2.Stmt.goto (fun v => Sum.inl (f v.1)))
      TM2.Stmt.halt
  let prog : tm.Λ ⊕ Fin 3 → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    fun q => match q with
    | Sum.inl l => liftStmt (tm.m l)
    | Sum.inr p =>
      if p = 0 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2 == some true)
            (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
              .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
            (.goto fun _ => Sum.inr 1)
      else if p = 1 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr 1)
            (.goto fun _ => Sum.inr 2)
      else
        .pop (Sum.inl true) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome)
            (.push (Sum.inr tm.k₀) (fun v => e.symm (v.2.getD false)) <|
              .goto fun _ => Sum.inr 2)
            (.goto fun _ => Sum.inl tm.main)
  let N : FinTM2 :=
    letI := tm.kFin
    letI := tm.ΛFin
    letI := tm.σFin
    { K := Bool ⊕ tm.K
      k₀ := Sum.inl false
      k₁ := Sum.inr tm.k₁
      Γ := G
      Λ := tm.Λ ⊕ Fin 3
      main := Sum.inr 0
      σ := tm.σ × Option Bool
      initialState := (tm.initialState, none)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let mk (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : ∀ k : Bool ⊕ tm.K, List (G k) :=
    fun k => match k with
    | Sum.inl false => i
    | Sum.inl true => a
    | Sum.inr k => S k
  have upd_inp (i a : List Bool) (i' : List (G (Sum.inl false))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl false) i' = mk i' a S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_aux (i a : List Bool) (a' : List (G (Sum.inl true))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl true) a' = mk i a' S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_inr (i a : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (G (Sum.inr k))) :
      Function.update (mk i a S) (Sum.inr k) v = mk i a (Function.update S k v) := by
    funext k'
    rcases k' with (_ | _) | k'
    · simp [Function.update, mk]
    · simp [Function.update, mk]
    · by_cases h : k' = k
      · subst h
        simp [Function.update, mk]
      · simp [Function.update, mk, h]
  let liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : N.Cfg :=
    ⟨c.l.map Sum.inl, (c.var, none), mk [] [] c.stk⟩
  let cfg (l : Fin 3) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : N.Cfg :=
    ⟨some (Sum.inr l), (tm.initialState, o), mk i a S⟩
  have stepAux_lift (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
      TM2.stepAux (liftStmt q) (v, none) (mk [] [] S) = liftCfg (TM2.stepAux q v S) := by
    induction q generalizing v S with
    | push k f q ih =>
      change TM2.stepAux (TM2.Stmt.push (Sum.inr k) (fun v => f v.1) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | peek k f q ih =>
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | pop k f q ih =>
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | load a q ih =>
      change TM2.stepAux (TM2.Stmt.load (fun v => (a v.1, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | branch f q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux, ih₁, ih₂]
      cases f v <;> rfl
    | goto f => rfl
    | halt => rfl
  have step_lift (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
      N.step (liftCfg c) = (tm.step c).map liftCfg := by
    rcases c with ⟨_ | l, v, S⟩
    · rfl
    · show some (TM2.stepAux (liftStmt (tm.m l)) (v, none) (mk [] [] S)) = _
      rw [stepAux_lift]
      rfl
  have iterate_lift (n : ℕ) (o : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
      (flip bind N.step)^[n] (o.map liftCfg) = ((flip bind tm.step)^[n] o).map liftCfg := by
    have hs : Function.Semiconj (Option.map liftCfg) (flip bind tm.step) (flip bind N.step) := by
      intro o
      rcases o with _ | c
      · rfl
      · show (tm.step c).map liftCfg = N.step (liftCfg c)
        rw [step_lift]
    exact ((hs.iterate_right n) o).symm
  have step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (false :: rest) a S) = some (cfg 1 (some false) rest a S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (false :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
      (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (true :: c :: rest) a S) =
        some (cfg 0 (some c) rest (c :: a) S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (true :: c :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o (b :: t) a S) = some (cfg 1 (some b) t a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o)
      (mk (b :: t) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, cfg]
    rfl
  have step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o [] a S) = some (cfg 2 none [] a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o) (mk [] a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg]
    rfl
  have step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] (c :: a) S) =
        some (cfg 2 (some c) [] a
          (Function.update S tm.k₀ (e.symm c :: S tm.k₀))) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] (c :: a) S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_aux, upd_inr, cfg]
    rfl
  have step_move_nil (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] [] S) = some (liftCfg ⟨some tm.main, tm.initialState, S⟩) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] [] S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk]
    rfl
  have parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
      (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg 0 o (BitstringEncoding.delimit s ++ rest) a S)) =
        some (cfg 1 (some false) rest (s.reverse ++ a) S) := by
    induction s generalizing a o with
    | nil => exact rIn_single (step_parse_false o rest a S)
    | cons c s ih =>
      have h1 := rIn_single (step_parse_true o c (BitstringEncoding.delimit s ++ rest) a S)
      have h2 := ih (c :: a) (some c)
      have := rIn_trans h1 h2
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg 1 o t a S)) =
        some (cfg 2 none [] a S) := by
    induction t generalizing o with
    | nil => exact rIn_single (step_erase_nil o a S)
    | cons b t ih =>
      have := rIn_trans (rIn_single (step_erase_cons o b t a S)) (ih (some b))
      simpa [Nat.add_comm] using this
  have move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg 2 o [] a S)) =
        some (liftCfg ⟨some tm.main, tm.initialState,
          Function.update S tm.k₀ ((a.map e.symm).reverse ++ S tm.k₀)⟩) := by
    induction a generalizing o S with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
      exact rIn_single (step_move_nil o S)
    | cons c a ih =>
      have := rIn_trans (rIn_single (step_move_cons o c a S)) (ih (some c) _)
      simp only [Function.update_self, Function.update_idem] at this
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have initList_N (l : List Bool) :
      initList N l = cfg 0 none l [] (fun _ => []) := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    rcases k with (_ | _) | k <;> rfl
  have initList_M (s : List (tm.Γ tm.k₀)) :
      liftCfg ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ =
        liftCfg (initList tm s) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp
    · rw [Function.update_of_ne h, dif_neg h]
  have haltList_lift (s : List (tm.Γ tm.k₁)) : liftCfg (haltList tm s) = haltList N s := by
    simp only [liftCfg, haltList, N]
    congr 1
    funext k
    rcases k with (_ | _) | k
    · rfl
    · rfl
    · by_cases h : k = tm.k₁
      · subst h
        simp only [mk]
      · simp only [mk, dif_neg h]
        split
        · rename_i heq
          exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ tm.K) = Sum.inr tm.k₁)) h
        · rfl
  have run_M {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
      (h : TM2OutputsInTime tm s (some out) T) :
      ∃ n ≤ T, (flip bind N.step)^[n] (some (liftCfg (initList tm s))) =
        some (haltList N out) := by
    obtain ⟨⟨n, hn⟩, hle⟩ := h
    refine ⟨n, hle, ?_⟩
    have := iterate_lift n (some (initList tm s))
    change (flip bind N.step)^[n] (Option.map liftCfg (some (initList tm s))) = _
    rw [this]
    refine (congrArg (Option.map liftCfg) hn).trans ?_
    show some (liftCfg (haltList tm out)) = _
    rw [haltList_lift]
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1
  set t := BitstringEncoding.bitEncode p.2
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : ∃ n ≤ (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length,
      (flip bind N.step)^[n] (some (initList N (BitstringEncoding.delimit s ++ t))) =
        some (haltList N (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))) := by
    rw [initList_N]
    have h1 := parse_run s t [] none (fun _ => [])
    have h2 := erase_run t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M (M.outputsFun p.1)
    have hcfg : (List.map e.symm (s.reverse ++ [])).reverse ++ [] =
        List.map e.invFun s := by
      simp [List.map_reverse, e]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime N l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end OMA.R_ComplexityTheory_P_eq_BPP_R1


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

/- ### Stack growth -/

/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- The output of a run is at most the input plus `maxPushes` per step. -/
lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm s (some out) T) : out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
  omega


/- ### The composed machine -/

section Comp

variable (M1 M2 : FinTM2)

/-- Stacks of the composed machine: those of `M1`, those of `M2`, and one Bool buffer. -/
abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Alphabets of the composed machine. -/
abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Bool))

/-- Labels: those of `M1`, those of `M2`, and two copy phases. -/
abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

/-- States: both machines' states and one buffered bit. -/
abbrev compσ := M1.σ × M2.σ × Option Bool

/-- `M1`'s statements, with `halt` replaced by a jump to the copy phase. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- `M2`'s statements. -/
def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

variable (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- The program of the composed machine. Phase `false` moves `M1`'s output onto the buffer
(reversing it), phase `true` moves the buffer onto `M2`'s input (reversing it back). -/
def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl M2.main))

/-- The composed machine. -/
def compTM : FinTM2 :=
  letI := M1.kFin; letI := M2.kFin; letI := M1.ΛFin; letI := M2.ΛFin
  letI := M1.σFin; letI := M2.σFin
  { K := compK M1 M2
    k₀ := Sum.inl M1.k₀
    k₁ := Sum.inr (Sum.inl M2.k₁)
    Γ := compΓ M1 M2
    Λ := compΛ M1 M2
    main := Sum.inl M1.main
    σ := compσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := compProg M1 M2 e1 e2 }

/-- Stacks of the composed machine from stacks of the parts and the buffer. -/
def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp


section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M1.K) (v : List (M1.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (Function.update S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (Function.update S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [mkStk]

/-- Configurations of `M1` inside the composed machine; a halted `M1` sits at the copy phase. -/
def liftCfg1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.elim (some (Sum.inr (Sum.inr false))) (fun l => some (Sum.inl l)),
    (c.var, M2.initialState, none), mkStk M1 M2 c.stk (fun _ => []) []⟩

/-- Configurations of `M2` inside the composed machine. -/
def liftCfg2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M1.initialState, c.var, none),
    mkStk M1 M2 (fun _ => []) c.stk []⟩

lemma stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (lift1 M1 M2 q) (v, M2.initialState, none) (mkStk M1 M2 S (fun _ => []) []) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | load a q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ) (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (lift2 M1 M2 q) (M1.initialState, v, none) (mkStk M1 M2 (fun _ => []) S []) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | load a q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift1 (l : M1.Λ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    (compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩) =
      some (liftCfg1 M1 M2 (TM2.stepAux (M1.m l) v S)) := by
  show some (TM2.stepAux (lift1 M1 M2 (M1.m l)) (v, M2.initialState, none)
    (mkStk M1 M2 S (fun _ => []) [])) = _
  rw [stepAux_lift1]

lemma step_lift2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c) = (M2.step c).map (liftCfg2 M1 M2) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (lift2 M1 M2 (M2.m l)) (M1.initialState, v, none)
      (mkStk M1 M2 (fun _ => []) S [])) = _
    rw [stepAux_lift2]
    rfl

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
      (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M1.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M1.step)^[n] (some (TM2.stepAux (M1.m l) v S)) = some d at h
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      exact ih _ _ h

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  have hs : Function.Semiconj (Option.map (liftCfg2 M1 M2)) (flip bind M2.step)
      (flip bind (compTM M1 M2 e1 e2).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M2.step c).map (liftCfg2 M1 M2) = (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c)
      rw [step_lift2]
  exact ((hs.iterate_right n) o).symm

end CompLemmas


section CompCopy

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- A configuration in one of the two copy phases. -/
def copyCfg (b : Bool) (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (x : M1.Γ M1.k₁) (t : List (M1.Γ M1.k₁)) (h : S1 M1.k₁ = x :: t) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 false (some (e1 x)) (Function.update S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
    Option.getD_some]
  rw [show mkStk M1 M2 (Function.update S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
    mkStk_update_buf]
  rfl

lemma step_copy0_nil (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (h : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none S1 S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inr (Sum.inl M2.k₀)) = S2 M2.k₀ from rfl, mkStk_update_inr]
  rfl

lemma step_copy1_nil (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 (fun _ => []) S2 [])) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 (fun _ => []) S2 [] (Sum.inr (Sum.inr ())) = [] from rfl, mkStk_update_buf]
  rfl

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (a : List Bool), S1 M1.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 false o S1 S2 a)) =
        some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : Function.update S1 M1.k₁ [] = S1 := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (Function.update S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · exact Function.update_idem _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
          Function.update S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_comp (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1 e2) s = liftCfg1 M1 M2 (initList M1 s) := by
  simp only [initList, liftCfg1]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M1.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

lemma initList_eq_update (s : List (M2.Γ M2.k₀)) :
    (⟨some M2.main, M2.initialState, Function.update (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    Function.update (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltList, h]

lemma haltList_comp (out : List (M2.Γ M2.k₁)) :
    liftCfg2 M1 M2 (haltList M2 out) = haltList (compTM M1 M2 e1 e2) out := by
  simp only [liftCfg2, haltList]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M2.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

end CompCopy


/-- Composition of polynomial-time machines whose intermediate alphabet is `Bool`. -/
theorem tm2_comp {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) : Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e1 : M1.Γ M1.k₁ → Bool := h1.outputAlphabet
  let e2 : Bool → M2.Γ M2.k₀ := h2.inputAlphabet.symm
  let c := maxPushes M1
  let N := compTM M1 M2 e1 e2
  let P : Polynomial ℕ := Polynomial.X + Polynomial.C c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := List.map h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := List.map h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := List.map h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := List.map h2.outputAlphabet.invFun (ec (g (f a))) with hout2
  have hr1 : TM2OutputsInTime M1 s1 (some out) (h1.time.eval L) := h1.outputsFun a
  have hlen := output_length_le M1 hr1
  obtain ⟨⟨n1, hn1⟩, hle1⟩ := hr1
  have hr2 : TM2OutputsInTime M2 s2 (some out2) (h2.time.eval (eb (f a)).length) :=
    h2.outputsFun (f a)
  obtain ⟨⟨n2, hn2⟩, hle2⟩ := hr2
  have A : ∃ n ≤ n1, (flip bind N.step)^[n] (some (initList N s1)) =
      some (copyCfg M1 M2 false none (haltList M1 out).stk (fun _ => []) []) := by
    refine ⟨n1, le_rfl, ?_⟩
    rw [initList_comp]
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have B := copy0_run M1 M2 e1 e2 (fun _ => []) out none (haltList M1 out).stk []
    (haltList_stk_k₁ M1 out)
  rw [haltList_update_k₁] at B
  have C := copy1_run M1 M2 e1 e2 ((out.map e1).reverse ++ []) none (fun _ => [])
  have hmid : ((((out.map e1).reverse ++ []).map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) = s2 := by
    simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.map_map, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (Option.map (liftCfg2 M1 M2)) hn2).trans
      (congrArg some (haltList_comp M1 M2 e1 e2 out2)))
  have hall := rIn_trans (rIn_trans (rIn_trans A B) C) D
  have hs1L : s1.length = L := by simp [hs1, hL]
  have houtL : out.length = (eb (f a)).length := by simp [hout]
  have hlen' : out.length ≤ L + c * h1.time.eval L := by
    have := hlen; rw [hs1L] at this; exact this
  have hPL : P.eval L = L + c * h1.time.eval L := by
    simp [P]
  have h2b : h2.time.eval (eb (f a)).length ≤ h2.time.eval (L + c * h1.time.eval L) := by
    apply eval_mono; rw [← houtL]; exact hlen'
  have hTL : T.eval L = h1.time.eval L + 2 * (L + c * h1.time.eval L) + 3 +
      h2.time.eval (L + c * h1.time.eval L) := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_comp, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero]
    have hle1' : n1 ≤ h1.time.eval L := hle1
    have hle2' : n2 ≤ h2.time.eval (eb (f a)).length := hle2
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M1⟩ := hf
  obtain ⟨M2⟩ := hg
  exact tm2_comp M1 M2


/- ### Running a machine on the second component -/

section PMR

variable (M : FinTM2)

/-- Stacks: input, stash, buffer (all Bool), then `M`'s. -/
abbrev pmrΓ (k : Fin 3 ⊕ M.K) : Type := Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev pmrΛ := M.Λ ⊕ Fin 5

abbrev pmrσ := M.σ × Option Bool

/-- `M`'s statements, with `halt` replaced by a jump to phase 3. -/
def liftP : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftP q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr 3)

variable (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def pmr0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2 == some true)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
      (.goto fun _ => Sum.inr 1)

def pmr1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 1)
      (.goto fun _ => Sum.inr 2)

def pmr2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 2) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def pmr3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .push (Sum.inr M.k₁) (fun _ => eo false) <| .goto fun _ => Sum.inr 4

def pmr4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₁) (fun v => eo (v.2.getD false)) <|
        .push (Sum.inr M.k₁) (fun _ => eo true) <| .goto fun _ => Sum.inr 4)
      .halt

/-- Phases: 0 parse the first block into the stash, 1 move the rest to the buffer, 2 buffer to
`M`'s input, 3 push the block terminator, 4 stash onto the output. -/
def pmrProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then pmr0 M else if p = 1 then pmr1 M else if p = 2 then pmr2 M ei
    else if p = 3 then pmr3 M eo else pmr4 M eo

def pmrTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inr M.k₁
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pmrProg M ei eo }

def pmrStk (i st b : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Fin 3 ⊕ M.K, List (pmrΓ M k)
  | .inl j => if j = 0 then i else if j = 1 then st else b
  | .inr k => S k

lemma pmrStk_update_inr (i st b : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (Function.update S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [pmrStk, Function.update_of_ne h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

end PMR


section PMRLemmas

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def cfgP (p : Fin 5) (o : Option Bool) (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st b S⟩

def liftCfgP (st : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M [] st [] c.stk⟩

lemma stepAux_liftP (st : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M [] st [] S) = liftCfgP M st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftP (st : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩) =
      some (liftCfgP M st (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M [] st [] S)) = _
  rw [stepAux_liftP]


lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) = some (liftCfgP M st d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (pmrTM M ei eo).step)^[n]
        ((pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩)) = _
      rw [step_liftP]
      exact ih _ _ h

lemma step0_true (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (true :: x :: rest) st b S) =
      some (cfgP M 0 (some x) rest (x :: st) b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (Function.update S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (Function.update S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]
  rfl

end PMRLemmas


section PMRRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

lemma parse_runP (b : List Bool) (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 0 o (delimit A ++ rest) st b S)) =
        some (cfgP M 1 (some false) rest (A.reverse ++ st) b S) := by
  induction A with
  | nil => intro st o; exact rIn_single (step0_false M ei eo o rest st b S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (step0_true M ei eo o x (delimit A ++ rest) st b S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma move_runP (st : List Bool) (S : ∀ k, List (M.Γ k)) (B : List Bool) :
    ∀ (b : List Bool) (o : Option Bool),
      ∃ n ≤ B.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 1 o B st b S)) = some (cfgP M 2 none [] st (B.reverse ++ b) S) := by
  induction B with
  | nil => intro b o; exact rIn_single (step1_nil M ei eo o st b S)
  | cons x B ih =>
    intro b o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step1_cons M ei eo o x B st b S)) (ih (x :: b) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (Function.update S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM] <;> rfl
  · simp [pmrStk, pmrTM]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = []) (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁ Z)⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (pmrTM M ei eo) Z := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM]
  · by_cases h : k = M.k₁
    · subst h; simp [pmrStk, pmrTM]; rfl
    · simp [pmrStk, pmrTM, h, hS k h]

end PMRRuns

lemma delimit_eq_flatMap (A : List Bool) :
    delimit A = (A.flatMap fun x => [true, x]) ++ [false] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [delimit, ih]

theorem isPolyTime_prodMap_right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : β → γ} (hg : IsPolyTime g) :
    IsPolyTime (fun p : α × β => (p.1, g p.2)) := by
  classical
  obtain ⟨H⟩ := hg
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : Bool → M.Γ M.k₁ := H.outputAlphabet.symm
  let N := pmrTM M ei eo
  let T : Polynomial ℕ := 3 * Polynomial.X + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact List.map_id _
  set sB : List (M.Γ M.k₀) := List.map H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) :=
    List.map H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : Function.update (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
        Function.update (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, List.map_reverse]
  rw [hmid, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n] (some (liftCfgP M (A.reverse ++ []) (initList M sB))) =
      some (cfgP M 3 none [] (A.reverse ++ []) [] (haltList M outM).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hr
    exact ⟨nM, hleM, run_liftP M ei eo _ nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none (A.reverse ++ []) (haltList M outM).stk)
  rw [haltList_stk_k₁] at h5
  have hS : ∀ k, k ≠ M.k₁ → (haltList M outM).stk k = [] := by
    intro k hk; simp [haltList, hk]
  have h6 : ∃ n ≤ (A.reverse ++ []).length + 1, (flip bind N.step)^[n]
      (some (cfgP M 4 none [] (A.reverse ++ []) []
        (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [Function.update_idem, Function.update_self] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) =
      List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = List.map H.outputAlphabet.invFun (delimit A ++ _)
    rw [delimit_eq_flatMap]
    simp [houtM, eo, List.map_flatMap]
    rfl
  rw [hout] at hall
  have hn : ((BitstringEncoding.toEncoding (α := α × β)).encode p).length =
      2 * A.length + 1 + B.length := by
    rw [henc]; simp [length_delimit]
  have hb : A.length + 1 + (B.length + 1) + ((B.reverse ++ []).length + 1) +
      H.time.eval B.length + 1 + ((A.reverse ++ []).length + 1) ≤
      T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length := by
    rw [hn]
    have hTm := eval_mono H.time (show B.length ≤ 2 * A.length + 1 + B.length by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_append, List.length_reverse, List.length_nil]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2))))
        (T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


/- ### Counted iteration -/

section IT

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

/-- 0: parse the value into the stash (reversed). -/
def it0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) := pmr0 M

/-- 1: consume one unary tick (three bits), or finish. -/
def it1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <| .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inr 4)

/-- 2: load the stash into `M`'s input, then run `M`. -/
def it2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

/-- 3: unload `M`'s output into the stash (reversed), then the next tick. -/
def it3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 3)
      (.goto fun _ => Sum.inr 1)

/-- 4: move the stash to the output stack. -/
def it4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 4)
      .halt

def itProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then it0 M else if p = 1 then it1 M else if p = 2 then it2 M ei
    else if p = 3 then it3 M eo else it4 M

def itTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inl 2
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := itProg M ei eo }

def cfgI (p : Fin 5) (o : Option Bool) (i st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st out S⟩

def liftCfgI (i : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M i [] [] c.stk⟩

lemma stepAux_liftI (i : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M i [] [] S) = liftCfgI M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftI (i : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩) =
      some (liftCfgI M i (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M i [] [] S)) = _
  rw [stepAux_liftI]

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) = some (liftCfgI M i d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (itTM M ei eo).step)^[n]
        ((itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩)) = _
      rw [step_liftI]
      exact ih _ _ h

lemma it0_true (o : Option Bool) (x : Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (true :: x :: rest) st out S) =
      some (cfgI M 0 (some x) rest (x :: st) out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgI]

lemma it0_false (o : Option Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (false :: rest) st out S) =
      some (cfgI M 1 (some false) rest st out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_tick (o : Option Bool) (b : Bool) (rest st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o (true :: b :: false :: rest) st [] S) =
      some (cfgI M 2 (some false) rest st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o [] st [] S) = some (cfgI M 4 none [] st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it2_cons (o : Option Bool) (x : Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i (x :: st) [] S) =
      some (cfgI M 2 (some x) i st [] (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it2_nil (o : Option Bool) (i : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i [] [] S) =
      some (liftCfgI M i ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, liftCfgI]

lemma it3_cons (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k))
    (x : M.Γ M.k₁) (t : List (M.Γ M.k₁)) (h : S M.k₁ = x :: t) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (Function.update S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma it4_cons (o : Option Bool) (x : Bool) (st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] (x :: st) out S) =
      some (cfgI M 4 (some x) [] st (x :: out) S) := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_2, cfgI]

lemma it4_nil (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] [] out S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] out S⟩ := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1]
  rfl

end IT


section ITRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

lemma parse_runI (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 0 o (delimit A ++ rest) st [] S)) =
        some (cfgI M 1 (some false) rest (A.reverse ++ st) [] S) := by
  induction A with
  | nil => intro st o; exact rIn_single (it0_false M ei eo o rest st [] S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (it0_true M ei eo o x (delimit A ++ rest) st [] S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (Function.update S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : Function.update S M.k₁ [] = S := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (Function.update S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact Function.update_idem _ _ _

lemma finish_runI (S : ∀ k, List (M.Γ k)) (st : List Bool) :
    ∀ (o : Option Bool) (out : List Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 4 o [] st out S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] (st.reverse ++ out) S⟩ := by
  induction st with
  | nil => intro o out; exact rIn_single (it4_nil M ei eo o out S)
  | cons x st ih =>
    intro o out
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it4_cons M ei eo o x st out S))
      (ih (some x) (x :: out))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    simp

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

end ITRuns

/-- The encoding of a unary counter. -/
lemma bitEncode_list_bool_cons (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

theorem isPolyTime_iterate {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (c : ℕ) (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + c) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (bitEncode a).length + c * u.length ≤ Lb →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
          List.length_reverse] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [Nat.mul_succ]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
      H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
      Polynomial.C (1 + c) * Polynomial.X + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, Nat.add_mul, Nat.one_mul]
      have : c * p.2.length ≤ c * n := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
          H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
          Polynomial.C (1 + c) * Polynomial.X + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
            H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
            Polynomial.C (1 + c) * Polynomial.X + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_const (b : β) : IsPolyTime (fun _ : α => b) := by
  let pushRev : List Bool →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
    fun l q => l.foldr (fun x acc => .push () (fun _ => x) acc) q
  let target : List Bool := bitEncode b
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.load (fun _ => none) <| .goto fun _ => ())
        (pushRev target.reverse (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have stepAux_pushRev (l : List Bool)
      (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
      (v : Option Bool) (st : List Bool) :
      TM2.stepAux (pushRev l q) v (fun _ => st) =
        TM2.stepAux q v (fun _ => l.reverse ++ st) := by
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih =>
      show TM2.stepAux (.push () (fun _ => x) (pushRev xs q)) v (fun _ => st) = _
      simp only [TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [List.reverse_cons, List.append_assoc]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, List.reverse_reverse, List.append_nil, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change List.map id target = target; simp
  have hb : s.length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval s.length
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_snd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_snd : IsPolyTime (Prod.snd : α × β → β) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop () (fun _ _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (true :: c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => true :: c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change List.map id (delimit s ++ t) = _
    simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change List.map id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (Polynomial.X : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_dup` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_dup : IsPolyTime (fun a : α => (a, a)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false) <|
            .push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (c :: rest) s1 s2) =
        some (cfg (some 0) rest (c :: s1) (c :: s2)) := by
    show some (TM2.stepAux (prog 0) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, upd2, cfg]; rfl
  have step0_nil (s1 s2 : List Bool) :
      N.step (cfg (some 0) [] s1 s2) = some (cfg (some 1) [] s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 2) s0 s1 (c :: s2)) =
        some (cfg (some 2) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step2_nil (s0 s1 : List Bool) :
      N.step (cfg (some 2) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) a s1 s2)) =
        some (cfg (some 1) [] (a.reverse ++ s1) (a.reverse ++ s2)) := by
    induction a generalizing s1 s2 with
    | nil => exact rIn_single (step0_nil s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_cons c a s1 s2)) (ih (c :: s1) (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * Polynomial.X + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change List.map id a = a; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change List.map id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * Polynomial.X + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * Polynomial.X + 3 : Polynomial ℕ).eval a.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_swap` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_swap : IsPolyTime (Prod.swap : α × β → β × α) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 1) (c :: rest) s1 s2) = some (cfg (some 1) rest s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 : List Bool) :
      N.step (cfg (some 1) [] s1 s2) = some (cfg (some 2) [] s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2) = some (cfg (some 2) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 s2 : List Bool) :
      N.step (cfg (some 2) s0 [] s2) = some (cfg (some 3) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2)) =
        some (cfg (some 3) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step3_nil (s0 s1 : List Bool) :
      N.step (cfg (some 3) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run3 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step3_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h1 := rIn_single (step3_cons (delimit u ++ a) [] c r)
      have h2 := ih (c :: u)
      have h := rIn_trans h1 h2
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change List.map id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_select` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_select :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 5) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ _ => none) <|
        .pop 0 (fun _ o => o) <|
        .pop 0 (fun v _ => v) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) <| .goto fun _ => 3)
    else if q = 3 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
    else
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 5)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest : List Bool) :
      N.step (cfg (some 0) (true :: true :: false :: rest) []) =
        some (cfg (some 1) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: true :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_false (rest : List Bool) :
      N.step (cfg (some 0) (true :: false :: false :: rest) []) =
        some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: false :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_true (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (true :: c :: rest) s1) = some (cfg (some 1) rest (c :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (true :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_false (rest s1 : List Bool) :
      N.step (cfg (some 1) (false :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 1) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 2) (c :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 2) none (mk (c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_nil (s1 : List Bool) :
      N.step (cfg (some 2) [] s1) = some (cfg (some 3) [] s1) := by
    show some (TM2.stepAux (prog 2) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step3_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 3) s0 (c :: s1)) = some (cfg (some 3) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 3) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_nil (s0 : List Bool) :
      N.step (cfg (some 3) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some 4) (true :: c :: rest) []) = some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (true :: c :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step4_false (rest : List Bool) :
      N.step (cfg (some 4) (false :: rest) []) = some (cfg none rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have run1 (s rest s1 : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (delimit s ++ rest) s1)) =
        some (cfg (some 2) rest (s.reverse ++ s1)) := by
    induction s generalizing s1 with
    | nil => exact rIn_single (step1_false rest s1)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step1_true c (delimit s ++ rest) s1)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [Nat.add_comm] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change List.map id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change List.map id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change List.map id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natSucc` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natSucc_incBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: isPolyTime_natSucc_incBits rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natSucc : IsPolyTime Nat.succ := by
  have incBits_encodePosNum (p : PosNum) :
      isPolyTime_natSucc_incBits (Computability.encodePosNum p) =
        Computability.encodePosNum (PosNum.succ p) := by
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih =>
      simp only [Computability.encodePosNum, PosNum.succ, isPolyTime_natSucc_incBits, ih]
  have incBits_encodeNat (n : ℕ) :
      isPolyTime_natSucc_incBits (Computability.encodeNat n) =
        Computability.encodeNat (Nat.succ n) := by
    unfold Computability.encodeNat
    have hsucc : ((Nat.succ n : ℕ) : Num) = Num.succ (n : Num) := by
      apply Num.to_nat_inj.1
      simp [Num.cast_succ]
    rw [hsucc]
    cases h : (n : Num) with
    | zero => rfl
    | pos p =>
      simp only [Computability.encodeNum, Num.succ, Num.succ']
      exact incBits_encodePosNum p
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.push 1 (fun _ => false) <| .load (fun _ => none) <| .goto fun _ => 0)
          (.push 0 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <| .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) (true :: rest) s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [true] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) = some (cfg (some 1) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run1 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run0 (s s1 : List Bool) :
      ∃ n ≤ 2 * s.length + s1.length + 2, (flip bind N.step)^[n] (some (cfg (some 0) s s1)) =
        some (cfg none (s1.reverse ++ isPolyTime_natSucc_incBits s) []) := by
    induction s generalizing s1 with
    | nil =>
      have h := rIn_trans (rIn_single (step0_nil s1)) (run1 [true] s1)
      exact rIn_mono h (by simp; omega)
    | cons c rest ih =>
      cases c with
      | false =>
        have h := rIn_trans (rIn_single (step0_false rest s1)) (run1 (true :: rest) s1)
        exact rIn_mono h (by simp; omega)
      | true =>
        have h := rIn_trans (rIn_single (step0_true rest s1)) (ih (false :: s1))
        have h' : (false :: s1).reverse ++ isPolyTime_natSucc_incBits rest =
            s1.reverse ++ isPolyTime_natSucc_incBits (true :: rest) := by
          simp [isPolyTime_natSucc_incBits, List.reverse_cons, List.append_assoc]
        rw [h'] at h
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 2
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (Nat.succ n)) = isPolyTime_natSucc_incBits s := by
    change List.map id (Computability.encodeNat (Nat.succ n)) = _
    rw [List.map_id, incBits_encodeNat]
  have hrun := run0 s []
  simp only [List.length_nil, List.reverse_nil, List.nil_append, add_zero] at hrun
  have hb : 2 * s.length + 2 ≤
      (2 * Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    change 2 * s.length + 2 ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval s.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natDouble` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natDouble_bits : List Bool → List Bool
  | [] => []
  | c :: rest => false :: c :: rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natDouble : IsPolyTime (fun n : ℕ => 2 * n) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .peek () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push () (fun _ => false) <| .load (fun _ => none) .halt)
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_nil : N.step (cfg (some ()) []) = some (cfg none []) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg none (false :: c :: rest)) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  have encodeNat_double (n : ℕ) :
      Computability.encodeNat (2 * n) =
        isPolyTime_natDouble_bits (Computability.encodeNat n) := by
    unfold Computability.encodeNat
    cases h : (n : Num) with
    | zero =>
      have hn : n = 0 := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      subst hn
      rfl
    | pos p =>
      have hn : (n : ℕ) = (p : ℕ) := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      have h2 : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
        apply Num.to_nat_inj.1
        simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hn]
        omega
      rw [h2]
      simp only [Computability.encodeNum]
      cases hp : Computability.encodePosNum p with
      | nil => exact absurd hp (Computability.encodePosNum_nonempty p)
      | cons c rest =>
        simp only [Computability.encodePosNum, hp, isPolyTime_natDouble_bits]
  have run_bits (s : List Bool) :
      ∃ m ≤ 1, (flip bind N.step)^[m] (some (cfg (some ()) s)) =
        some (cfg none (isPolyTime_natDouble_bits s)) := by
    cases s with
    | nil => exact rIn_single step_nil
    | cons c rest => exact rIn_single (step_cons c rest)
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 1
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (2 * n)) = isPolyTime_natDouble_bits s := by
    change List.map id (Computability.encodeNat (2 * n)) = _
    rw [List.map_id, encodeNat_double n]
  have hb : 1 ≤ (1 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono (run_bits s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryLen` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryLen_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryLen_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryLen :
    IsPolyTime (fun x : List Bool => List.replicate x.length false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryLen_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryLen_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryLen_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryLen_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (a :: b :: c :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) =
        some (cfg (some 1) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (bitEncode x) (List.replicate k false))) =
        some (cfg (some 1) [] (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) [] _)) = _
      simpa using rIn_single (step0_nil (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (bitEncode (b :: xs)) (List.replicate k false)) =
          some (cfg (some 0) (bitEncode xs) (List.replicate (k + 1) false)) :=
        step0_cons true b false (bitEncode xs) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryLen_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step1_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 false (List.replicate k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2
            outputsFun := fun x => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode x) = bitEncode x := by
    change List.map id (bitEncode x) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate x.length false)) =
      isPolyTime_unaryLen_uEnc x.length := by
    change List.map id (bitEncode (List.replicate x.length false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (x.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (bitEncode x) [])) =
        some (cfg none (isPolyTime_unaryLen_uEnc x.length) []) := by
    have h0 := run0 x 0
    have h1 := run1 [] x.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1
    exact rIn_trans h0 h1
  have hb : (x.length + 1) + (x.length + 1) ≤
      (Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := List Bool)).encode x).length := by
    change _ ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode x).length
    rw [bitEncode_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryAdd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryAdd_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryAdd_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryAdd :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length + p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryAdd_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryAdd_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryAdd_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryAdd_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1) =
        some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) rest s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1) = some (cfg (some 1) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s1 : List Bool) :
      N.step (cfg (some 1) [] s1) = some (cfg (some 2) [] s1) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1)) =
        some (cfg (some 2) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 : List Bool) :
      N.step (cfg (some 2) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false))) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _)) = _
      simpa using rIn_single (step0_false rest (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false)) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest) (List.replicate (k + 1) false)) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate k false))) =
        some (cfg (some 2) [] (List.replicate (y.length + k) false)) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _)) = _
      simpa using rIn_single (step1_nil (List.replicate k false))
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys)) (List.replicate k false)) =
          some (cfg (some 1) (bitEncode ys) (List.replicate (k + 1) false)) :=
        step1_cons true b false (bitEncode ys) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run2 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryAdd_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step2_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 false (List.replicate k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length + y.length) false)) =
      isPolyTime_unaryAdd_uEnc (x.length + y.length) := by
    change List.map id (bitEncode (List.replicate (x.length + y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) + (x.length + y.length + 1),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [])) =
        some (cfg none (isPolyTime_unaryAdd_uEnc (x.length + y.length)) []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length
    have h2 := run2 [] (x.length + y.length)
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    rw [Nat.add_comm y.length x.length] at h1
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) + (x.length + y.length + 1) ≤
      (Polynomial.X + 3 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryMul` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryMul_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryMul_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length * p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryMul_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryMul_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih]
  have uEnc_add (a b : ℕ) :
      isPolyTime_unaryMul_uEnc a ++ isPolyTime_unaryMul_uEnc b =
        isPolyTime_unaryMul_uEnc (a + b) := by
    induction a with
    | zero => simp [isPolyTime_unaryMul_uEnc]
    | succ a ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih, Nat.succ_add]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryMul_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 6 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 5)
    else if q = 3 then
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 3 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 4 then
      .pop 3 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 5)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else if k = 2 then s2 else s3
  have upd0 (s0 s1 s2 s3 s0' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 0 s0' = mk s0' s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s3 s1' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 1 s1' = mk s0 s1' s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s3 s2' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 2 s2' = mk s0 s1 s2' s3 := by
    funext k; fin_cases k <;> rfl
  have upd3 (s0 s1 s2 s3 s3' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 3 s3' = mk s0 s1 s2 s3' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 s3 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2 s3⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3) =
        some (cfg (some 0) rest (false :: s1) s2 s3) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2 s3) = some (cfg (some 1) rest s1 s2 s3) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1 s2 s3) =
        some (cfg (some 1) rest s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) [] s1 s2 s3) = some (cfg (some 2) [] s1 s2 s3) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2 s3) = some (cfg (some 3) s0 s1 s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step2_nil (s0 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 [] s2 s3) = some (cfg (some 5) s0 [] s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2) s3) =
        some (cfg (some 3) (true :: false :: false :: s0) s1 s2 (false :: s3)) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2) s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, upd3, cfg]; rfl
  have step3_nil (s0 s1 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 [] s3) = some (cfg (some 4) s0 s1 [] s3) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [] s3)) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_cons (s0 s1 s2 : List Bool) (c : Bool) (s3 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 (c :: s3)) =
        some (cfg (some 4) s0 s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 (c :: s3))) = _
    simp [prog, TM2.stepAux, mk, upd2, upd3, cfg]; rfl
  have step4_nil (s0 s1 s2 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 []) = some (cfg (some 2) s0 s1 s2 []) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 [])) = _
    simp [prog, TM2.stepAux, mk, upd3, cfg]; rfl
  have step5_cons (s0 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 5) s0 [] (c :: s2) []) = some (cfg (some 5) s0 [] s2 []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] (c :: s2) [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step5_nil (s0 : List Bool) :
      N.step (cfg (some 5) s0 [] [] []) = some (cfg none s0 [] [] []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false) [] [])) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false) [] []) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _ [] [])) = _
      simpa using rIn_single (step0_false rest (List.replicate k false) [] [])
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false) [] []) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest)
            (List.replicate (k + 1) false) [] []) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest)
          (List.replicate k false) [] []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (m k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate m false) (List.replicate k false) [])) =
        some (cfg (some 2) [] (List.replicate m false) (List.replicate (y.length + k) false) []) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _ _ [])) = _
      simpa using rIn_single (step1_nil (List.replicate m false) (List.replicate k false) [])
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys))
            (List.replicate m false) (List.replicate k false) []) =
          some (cfg (some 1) (bitEncode ys)
            (List.replicate m false) (List.replicate (k + 1) false) []) :=
        step1_cons true b false (bitEncode ys) (List.replicate m false) (List.replicate k false) []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run5 (s0 : List Bool) (r : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 5) s0 [] (List.replicate r false) [])) =
        some (cfg none s0 [] [] []) := by
    induction r with
    | zero => exact rIn_single (step5_nil s0)
    | succ r ih =>
      have h := rIn_trans (rIn_single (step5_cons s0 false (List.replicate r false))) ih
      exact rIn_mono h (by omega)
  have run3 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 4) (isPolyTime_unaryMul_uEnc r ++ s0) s1 []
          (List.replicate (r + t) false)) := by
    induction r generalizing s0 t with
    | zero =>
      simp only [List.replicate_zero, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      exact rIn_single (step3_nil s0 s1 (List.replicate t false))
    | succ r ih =>
      have h1 : N.step (cfg (some 3) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) =
          some (cfg (some 3) (true :: false :: false :: s0) s1 (List.replicate r false)
            (List.replicate (t + 1) false)) :=
        step3_cons s0 s1 false (List.replicate r false) (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (true :: false :: false :: s0) (t + 1))
      rw [uEnc_succ_append] at h
      have hlen : r + (t + 1) = r + 1 + t := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run4 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ t + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 2) s0 s1 (List.replicate (t + r) false) []) := by
    induction t generalizing r with
    | zero =>
      simp only [List.replicate_zero, zero_add]
      exact rIn_single (step4_nil s0 s1 (List.replicate r false))
    | succ t ih =>
      have h1 : N.step (cfg (some 4) s0 s1 (List.replicate r false)
            (List.replicate (t + 1) false)) =
          some (cfg (some 4) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) :=
        step4_cons s0 s1 (List.replicate r false) false (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (r + 1))
      have hlen : t + (r + 1) = t + 1 + r := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run2 (s0 : List Bool) (m r : ℕ) :
      ∃ n ≤ m * (2 * r + 3) + (r + 2), (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate m false) (List.replicate r false) [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (m * r) ++ s0) [] [] []) := by
    induction m generalizing s0 with
    | zero =>
      simp only [List.replicate_zero, zero_mul, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      have h := rIn_trans (rIn_single (step2_nil s0 (List.replicate r false) [])) (run5 s0 r)
      exact rIn_mono h (by omega)
    | succ m ih =>
      have h1 := rIn_single (step2_cons s0 false (List.replicate m false)
        (List.replicate r false) [])
      have h3 := run3 s0 (List.replicate m false) r 0
      have h4 := run4 (isPolyTime_unaryMul_uEnc r ++ s0) (List.replicate m false) 0 r
      have hrest := ih (isPolyTime_unaryMul_uEnc r ++ s0)
      simp only [List.replicate_zero, add_zero] at h3 h4
      have h := rIn_trans (rIn_trans (rIn_trans h1 h3) h4) hrest
      have hcat : isPolyTime_unaryMul_uEnc (m * r) ++ (isPolyTime_unaryMul_uEnc r ++ s0) =
          isPolyTime_unaryMul_uEnc ((m + 1) * r) ++ s0 := by
        rw [← List.append_assoc, uEnc_add, Nat.add_mul, one_mul]
      rw [hcat] at h
      exact rIn_mono h (by
        have : (m + 1) * (2 * r + 3) = m * (2 * r + 3) + (2 * r + 3) := by ring
        omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length * y.length) false)) =
      isPolyTime_unaryMul_uEnc (x.length * y.length) := by
    change List.map id (bitEncode (List.replicate (x.length * y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [] [] [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (x.length * y.length)) [] [] []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length 0
    have h2 := run2 [] x.length y.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)) ≤
      (2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    nlinarith
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natLt` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natLt_cmpBits (acc : Bool) : List Bool → List Bool → Bool
  | [], [] => acc
  | [], _ :: _ => true
  | _ :: _, [] => false
  | ba :: sa, bb :: sb =>
      isPolyTime_natLt_cmpBits (if ba == bb then acc else bb) sa sb

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have hone : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
  have pos_pos : ∀ p : PosNum, 0 < (p : ℕ) := by
    intro p
    induction p with
    | one => decide
    | bit0 p ih => simp only [PosNum.cast_bit0]; omega
    | bit1 p ih => simp only [PosNum.cast_bit1]; omega
  have cmp_pos (p q : PosNum) (acc : Bool) :
      isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p) (Computability.encodePosNum q) =
        if (p : ℕ) < (q : ℕ) then true else if (p : ℕ) = (q : ℕ) then acc else false := by
    induction p generalizing q acc with
    | one =>
      cases q with
      | one => simp [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
      | bit0 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit1 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
    | bit0 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q') by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits true (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' true]
        simp only [PosNum.cast_bit0, PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' + 1 by omega]
    | bit1 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits false (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' false]
        simp only [PosNum.cast_bit1, PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' by omega]
        · simp [h, show ¬((q' : ℕ) + q' + 1 < q' + q') by omega]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q') by omega,
            show (p' : ℕ) + p' + 1 ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
  have cmp_nat (m n : ℕ) :
      isPolyTime_natLt_cmpBits false (Computability.encodeNat m) (Computability.encodeNat n) =
        decide (m < n) := by
    unfold Computability.encodeNat
    cases hm : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        subst hm0; subst hn0; rfl
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        have hq := pos_pos q
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum q with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hm0, hnq]
          exact (decide_eq_true hq).symm
    | pos p =>
      have hmp : m = (p : ℕ) := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      have hp := pos_pos p
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum p with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hmp, hn0]
          exact (decide_eq_false (by omega)).symm
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum, cmp_pos p q false, hmp, hnq]
        by_cases hlt : (p : ℕ) < (q : ℕ)
        · simp [hlt]
        · simp [hlt]
  let cmpStmt (acc : Bool) :
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) :=
    .pop 2 (fun _ o => (o, none)) <|
      .pop 0 (fun v o => (v.1, o)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.2.isSome)
          (.branch (fun v => if v.1 == v.2 then acc else v.2.getD false)
            (.load (fun _ => (none, none)) <| .goto fun _ => 3)
            (.load (fun _ => (none, none)) <| .goto fun _ => 2))
          (.load (fun _ => (none, none)) <| .goto fun _ => 4))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => acc) <| .load (fun _ => (none, none)) .halt))
  let prog : Fin 6 →
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1 == some true)
          (.pop 0 (fun _ o => (o, none)) <|
            .push 1 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 0)
          (.load (fun _ => (none, none)) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 1)
          (.load (fun _ => (none, none)) <| .goto fun _ => 2)
    else if q = 2 then
      cmpStmt false
    else if q = 3 then
      cmpStmt true
    else if q = 4 then
      .pop 2 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 4)
          (.push 0 (fun _ => false) <| .load (fun _ => (none, none)) .halt)
    else
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => true) <| .load (fun _ => (none, none)) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, (none, none), mk s0 s1 s2⟩
  let accLab (acc : Bool) : Fin 6 := if acc then 3 else 2
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) s0 s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, upd2, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) s0 [] s2) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_cons (c : Bool) (sa : List Bool) :
      N.step (cfg (some 4) [] [] (c :: sa)) = some (cfg (some 4) [] [] sa) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] (c :: sa))) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_nil :
      N.step (cfg (some 4) [] [] []) = some (cfg none [false] [] []) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_cons (c : Bool) (sb : List Bool) :
      N.step (cfg (some 5) (c :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk (c :: sb) [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_nil :
      N.step (cfg (some 5) [] [] []) = some (cfg none [true] [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_nil (acc : Bool) :
      N.step (cfg (some (accLab acc)) [] [] []) = some (cfg none [acc] [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_cons (acc bb : Bool) (sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_nil (acc ba : Bool) (sa : List Bool) :
      N.step (cfg (some (accLab acc)) [] [] (ba :: sa)) = some (cfg (some 4) [] [] sa) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_cons (acc ba bb : Bool) (sa sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] (ba :: sa)) =
        some (cfg (some (accLab (if ba == bb then acc else bb))) sb [] sa) := by
    cases acc <;> cases ba <;> cases bb <;> (
      dsimp only [accLab, cfg]
      simp [N, FinTM2.step, TM2.step, prog, cmpStmt, TM2.stepAux, mk]
      congr 2; funext k; fin_cases k <;> rfl)
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) s0 [] (r.reverse ++ s2)) := by
    induction r generalizing s2 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (sa : List Bool) :
      ∃ n ≤ sa.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) [] [] sa)) =
        some (cfg none [false] [] []) := by
    induction sa with
    | nil => exact rIn_single step4_nil
    | cons c sa ih =>
      have h := rIn_trans (rIn_single (step4_cons c sa)) ih
      simpa [Nat.add_comm] using h
  have run5 (sb : List Bool) :
      ∃ n ≤ sb.length + 1, (flip bind N.step)^[n] (some (cfg (some 5) sb [] [])) =
        some (cfg none [true] [] []) := by
    induction sb with
    | nil => exact rIn_single step5_nil
    | cons c sb ih =>
      have h := rIn_trans (rIn_single (step5_cons c sb)) ih
      simpa [Nat.add_comm] using h
  have run_cmp (sa sb : List Bool) (acc : Bool) :
      ∃ n ≤ sa.length + sb.length + 2,
        (flip bind N.step)^[n] (some (cfg (some (accLab acc)) sb [] sa)) =
          some (cfg none [isPolyTime_natLt_cmpBits acc sa sb] [] []) := by
    induction sa generalizing sb acc with
    | nil =>
      cases sb with
      | nil => exact rIn_mono (rIn_single (step_cmp_nil_nil acc)) (by omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_nil_cons acc bb sb)) (run5 sb)
        exact rIn_mono h (by simp; omega)
    | cons ba sa ih =>
      cases sb with
      | nil =>
        have h := rIn_trans (rIn_single (step_cmp_cons_nil acc ba sa)) (run4 sa)
        exact rIn_mono h (by simp; omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_cons_cons acc ba bb sa sb))
          (ih sb (if ba == bb then acc else bb))
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨m, n⟩
  set a := Computability.encodeNat m
  set b := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ × ℕ)).encode (m, n)) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool)).encode (decide (m < n))) =
      [isPolyTime_natLt_cmpBits false a b] := by
    change List.map id [decide (m < n)] = _
    rw [List.map_id, cmp_nat m n]
  have hrun : ∃ k ≤ (a.length + 1) + (a.length + 1) + (a.length + b.length + 2),
      (flip bind N.step)^[k] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none [isPolyTime_natLt_cmpBits false a b] [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run_cmp a b false
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (a.length + 1) + (a.length + b.length + 2) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨k, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) :=
  OMA.R_ComplexityTheory_P_eq_BPP_R1.comp_fst (γ := β) id isPolyTime_id

theorem isPolyTime_comp' {f : α → β} {g : β → γ} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun x => g (f x)) := isPolyTime_comp hf hg

theorem isPolyTime_prodMap_left {f : α → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × β => (f p.1, p.2)) := by
  have h := isPolyTime_comp' (isPolyTime_swap (α := β) (β := γ))
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := β) hf) (isPolyTime_swap (α := α) (β := β)))
  exact h

theorem isPolyTime_pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  have h := isPolyTime_comp' (isPolyTime_prodMap_left (β := γ) hf)
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := α) hg) (isPolyTime_dup (α := α)))
  exact h

theorem isPolyTime_ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp' (isPolyTime_select (β := β)) (isPolyTime_pair hc (isPolyTime_pair hf hg))

theorem isPolyTime_unaryPoly (q : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => List.replicate (q.eval x.length) false) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    simpa using isPolyTime_comp' isPolyTime_unaryAdd (isPolyTime_pair hp hr)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    induction k with
    | zero => simpa using isPolyTime_const (α := List Bool) (List.replicate a false)
    | succ k ih =>
      have h := isPolyTime_comp' isPolyTime_unaryMul (isPolyTime_pair ih isPolyTime_unaryLen)
      simpa [pow_succ, mul_assoc] using h

/- ## Assembly of H2 -/

lemma length_encodePosNum_succ (p : PosNum) :
    (Computability.encodePosNum (PosNum.succ p)).length ≤
      (Computability.encodePosNum p).length + 1 := by
  induction p with
  | one => simp [PosNum.succ, Computability.encodePosNum]
  | bit0 p _ => simp [PosNum.succ, Computability.encodePosNum]
  | bit1 p ih => simp [PosNum.succ, Computability.encodePosNum]; omega

lemma length_encodeNat_succ (n : ℕ) :
    (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1 := by
  unfold Computability.encodeNat
  have : ((n + 1 : ℕ) : Num) = Num.succ (n : Num) := by
    apply Num.to_nat_inj.1; simp [Num.cast_succ]
  rw [this]
  cases h : (n : Num) with
  | zero => simp [Num.succ, Num.succ', Computability.encodeNum, Computability.encodePosNum]
  | pos p =>
    simpa [Num.succ, Num.succ', Computability.encodeNum] using length_encodePosNum_succ p

end OMA.PolyTimeLib


namespace BoundedWitness

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib Turing

theorem isPolyTime_not : IsPolyTime Bool.not := by
  obtain ⟨M⟩ := isPolyTime_id (α := Bool)
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => ?_ }⟩
  convert M.outputsFun a using 1
  cases a <;> simp [Equiv.boolNot, BitstringEncoding.toEncoding]

private theorem iterate_succ_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- Compute a bit-list length as a binary natural via a counted loop. -/
theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := by
  have size (n : ℕ) : (bitEncode n.succ).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_succ n
  have iterate := isPolyTime_iterate Nat.succ isPolyTime_natSucc 1 size
  have length : IsPolyTime (fun xs : List Bool => Nat.succ^[xs.length] 0) :=
    isPolyTime_comp' iterate (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  simpa only [iterate_succ_zero] using length

end BoundedWitness


/- A linear-time machine for appending two lists in the pinned encoding. -/

namespace PnpBitLists

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

private abbrev Stacks := Fin 2
private abbrev Label := Fin 3
private abbrev Register := Option Bool
private abbrev Statement := TM2.Stmt (fun _ : Stacks => Bool) Label Register

private def program (label : Label) : Statement :=
  if label = 0 then
    -- A first-component bit has the form true,true,true,b,true,false.
    .pop 0 (fun _ bit => bit) <|
      .branch (· == some true)
        (.pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
        (.load (fun _ => none) <| .goto (fun _ => 1))
  else if label = 1 then
    -- A second-component bit has the form true,b,false.
    .pop 0 (fun _ bit => bit) <|
      .branch Option.isSome
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch Option.isSome
        (.push 0 (fun _ => false) <| .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 2))
        (.load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Stacks
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Label
  main := 0
  σ := Register
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Stacks → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_input (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
  funext k
  fin_cases k <;> rfl

private def config (label : Option Label) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩

private theorem step_first (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 0) (true :: true :: true :: b :: true :: false :: rest) buffer) =
      some (config (some 0) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none
    (stackLists (true :: true :: true :: b :: true :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_separator (rest buffer : List Bool) :
    machine.step (config (some 0) (false :: rest) buffer) = some (config (some 1) rest buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (false :: rest) buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_second (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 1) (true :: b :: false :: rest) buffer) =
      some (config (some 1) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 1) none (stackLists (true :: b :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_second_done (buffer : List Bool) :
    machine.step (config (some 1) [] buffer) = some (config (some 2) [] buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists [] buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_return (b : Bool) (output buffer : List Bool) :
    machine.step (config (some 2) output (b :: buffer)) =
      some (config (some 2) (true :: b :: false :: output) buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists output (b :: buffer))) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_halt (output : List Bool) :
    machine.step (config (some 2) output []) = some (config none output []) := by
  change some (TM2.stepAux (program 2) none (stackLists output [])) = _
  simp [program, TM2.stepAux, stackLists, update_buffer, config]; rfl

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

private theorem encode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]

private theorem encode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]; omega

private theorem run_first (xs rest buffer : List Bool) :
    ∃ n ≤ xs.length + 1, (flip bind machine.step)^[n]
      (some (config (some 0) (delimit (bitEncode xs) ++ rest) buffer)) =
        some (config (some 1) rest (xs.reverse ++ buffer)) := by
  induction xs generalizing buffer with
  | nil => exact rIn_single (step_separator rest buffer)
  | cons b xs ih =>
    have next := step_first b (delimit (bitEncode xs) ++ rest) buffer
    have run := rIn_trans (rIn_single next) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [List.reverse_cons, encode_append, encode_cons, List.append_assoc]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [List.append_nil] at first
  have run := rIn_trans (rIn_trans first (run_second y x.reverse))
    (run_return (y.reverse ++ x.reverse) [])
  let n := Classical.choose run
  have hn : n ≤ (x.length+1) + (y.length+1) + ((y.reverse ++ x.reverse).length+1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind machine.step)^[n]
        (some (initList machine (List.map id (delimit (bitEncode x) ++ bitEncode y)))) =
      some (haltList machine (List.map id (bitEncode (x ++ y))))
    have init_eq (l : List Bool) : initList machine l = config (some 0) l [] := by
      simp only [initList, config, machine]
      rfl
    have halt_eq (l : List Bool) : haltList machine l = config none l [] := by
      simp only [haltList, config, machine]
      rfl
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.reverse_append, List.reverse_reverse, List.append_nil] using path
  · change n ≤ (Polynomial.X + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [List.length_append, List.length_reverse] at hn
    simp [encode_length]
    omega


end PnpBitLists


/- A linear-time parser for a triple-framed bit-list field and its raw suffix. -/

namespace PnpFrames

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

def splitField : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | [true] => ([], [])
  | [true, b] => ([b], [])
  | true :: b :: _ :: rest => (b :: (splitField rest).1, (splitField rest).2)

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b::xs) = true :: b :: false :: bitEncode xs := rfl

theorem split_encoded (xs tail : List Bool) :
    splitField (bitEncode xs ++ false :: tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [encode_cons]
    change (b :: (splitField (bitEncode xs ++ false :: tail)).1,
      (splitField (bitEncode xs ++ false :: tail)).2) = _
    rw [ih]

theorem split_encoded_end (xs : List Bool) : splitField (bitEncode xs) = (xs, []) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [encode_cons]
    change (b :: (splitField (bitEncode xs)).1, (splitField (bitEncode xs)).2) = _
    rw [ih]

private abbrev State := Option Bool
private abbrev Mark := Fin 2
private abbrev Tape := Fin 2
private abbrev Cmd := TM2.Stmt (fun _ : Tape => Bool) Mark State

private def skipTwo (next : Cmd) : Cmd :=
  .pop 0 (fun previous _ => previous) <| .pop 0 (fun previous _ => previous) next

private def separator : Cmd :=
  .push 0 (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => 1)

private def fieldProg (label : Mark) : Cmd :=
  if label = 0 then
    .pop 0 (fun _ v => v) <|
      .branch Option.isSome
        (.pop 0 (fun _ v => v) <|
          .pop 0 (fun old _ => old) <|
          .branch (· == some true)
            (.pop 0 (fun _ v => v) <|
              .branch Option.isSome
                (.pop 0 (fun _ v => v) <|
                  .pop 0 (fun old _ => old) <|
                  .pop 0 (fun old _ => old) <|
                  skipTwo (.push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0)))
                separator)
            separator)
        separator
  else
    .pop 1 (fun _ v => v) <|
      .branch Option.isSome
        (.push 0 (fun _ => false) <|
          .push 0 (fun _ => true) <|
          .push 0 (·.getD false) <|
          .push 0 (fun _ => true) <|
          .push 0 (fun _ => true) <|
          .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) .halt)

private abbrev fieldMachine : FinTM2 where
  K := Tape
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Mark
  main := 0
  σ := State
  initialState := none
  m := fieldProg

private def stateLists (input buffer : List Bool) : Tape → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_zero (input buffer next : List Bool) :
    Function.update (stateLists input buffer) 0 next = stateLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_one (input buffer next : List Bool) :
    Function.update (stateLists input buffer) 1 next = stateLists input next := by
  funext k
  fin_cases k <;> rfl

private def cfg (label : Option Mark) (input buffer : List Bool) : fieldMachine.Cfg :=
  ⟨label, none, stateLists input buffer⟩

private theorem parse_next (b : Bool) (rest buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode (true :: b :: rest)) buffer) =
      some (cfg (some 0) (bitEncode rest.tail) (b :: buffer)) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode (true :: b :: rest)) buffer)) = _
  cases b <;> cases rest <;>
    simp [encode_cons, fieldProg, separator, skipTwo, TM2.stepAux,
      stateLists, update_zero, update_one, cfg]
  all_goals rfl

private theorem parse_empty (buffer : List Bool) :
    fieldMachine.step (cfg (some 0) [] buffer) = some (cfg (some 1) [false] buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists [] buffer)) = _
  simp [fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem parse_short (buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode [true]) buffer) = some (cfg (some 1) [false] buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode [true]) buffer)) = _
  simp [encode_cons, fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem parse_separator (rest buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode (false :: rest)) buffer) =
      some (cfg (some 1) (false :: bitEncode rest) buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode (false :: rest)) buffer)) = _
  simp [encode_cons, fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem return_next (b : Bool) (output buffer : List Bool) :
    fieldMachine.step (cfg (some 1) output (b :: buffer)) =
      some (cfg (some 1) (true :: true :: true :: b :: true :: false :: output) buffer) := by
  change some (TM2.stepAux (fieldProg 1) none (stateLists output (b :: buffer))) = _
  cases b <;> simp [fieldProg, TM2.stepAux, stateLists, update_zero, update_one, cfg]
  all_goals rfl

private theorem return_done (output : List Bool) :
    fieldMachine.step (cfg (some 1) output []) = some (cfg none output []) := by
  change some (TM2.stepAux (fieldProg 1) none (stateLists output [])) = _
  simp [fieldProg, TM2.stepAux, stateLists, update_one, cfg]
  rfl

private theorem run_parse (raw buffer : List Bool) :
    ∃ n ≤ raw.length+1, (flip bind fieldMachine.step)^[n]
      (some (cfg (some 0) (bitEncode raw) buffer)) =
      some (cfg (some 1) (false :: bitEncode (splitField raw).2)
        ((splitField raw).1.reverse ++ buffer)) := by
  match raw with
  | [] => exact rIn_single (parse_empty buffer)
  | false :: rest =>
    exact rIn_mono (rIn_single (parse_separator rest buffer)) (by simp)
  | [true] =>
    exact rIn_mono (rIn_single (parse_short buffer)) (by simp)
  | [true, b] =>
    have run := rIn_trans (rIn_single (parse_next b [] buffer)) (rIn_single (parse_empty (b :: buffer)))
    exact rIn_mono run (by simp)
  | true :: b :: c :: rest =>
    have run := rIn_trans (rIn_single (parse_next b (c :: rest) buffer)) (run_parse rest (b :: buffer))
    simp only [splitField, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)
termination_by raw.length

private theorem run_return (buffer suffix out : List Bool) :
    ∃ n ≤ buffer.length+1, (flip bind fieldMachine.step)^[n]
      (some (cfg (some 1) (delimit (bitEncode out) ++ suffix) buffer)) =
      some (cfg none (delimit (bitEncode (buffer.reverse ++ out)) ++ suffix) []) := by
  induction buffer generalizing out with
  | nil => exact rIn_single (return_done _)
  | cons b buffer ih =>
    have step := return_next b (delimit (bitEncode out) ++ suffix) buffer
    change fieldMachine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) (b :: buffer)) =
      some (cfg (some 1) (delimit (bitEncode (b :: out)) ++ suffix) buffer) at step
    have run := rIn_trans (rIn_single step) (ih (b :: out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem size_encode (raw : List Bool) : (bitEncode raw).length = 3 * raw.length := by
  induction raw with
  | nil => rfl
  | cons b raw ih => simp [encode_cons, ih]; omega

private theorem size_left (raw : List Bool) : (splitField raw).1.length ≤ raw.length := by
  fun_induction splitField raw <;> simp_all
  all_goals omega

/-- The parser consumes canonical frames until the first separator at a frame boundary.
    Its behavior on every malformed payload is specified by the total `splitField`. -/
theorem isPolyTime_splitField : IsPolyTime splitField := by
  refine ⟨{ tm := fieldMachine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2, outputsFun := fun raw => ?_ }⟩
  have run := rIn_trans (run_parse raw [])
    (show ∃ n ≤ ((splitField raw).1.reverse ++ []).length + 1,
      (flip bind fieldMachine.step)^[n]
        (some (cfg (some 1) (false :: bitEncode (splitField raw).2)
          ((splitField raw).1.reverse ++ []))) = _ from
          run_return ((splitField raw).1.reverse ++ []) (bitEncode (splitField raw).2) [])
  let n := Classical.choose run
  have hn : n ≤ raw.length + 1 + (((splitField raw).1.reverse ++ []).length + 1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · have init_eq (l : List Bool) : initList fieldMachine l = cfg (some 0) l [] := by
      simp only [initList, cfg, fieldMachine]
      rfl
    have halt_eq (l : List Bool) : haltList fieldMachine l = cfg none l [] := by
      simp only [haltList, cfg, fieldMachine]
      rfl
    change (flip bind fieldMachine.step)^[n] (some (initList fieldMachine (List.map id (bitEncode raw)))) =
      some (haltList fieldMachine (List.map id (delimit (bitEncode (splitField raw).1) ++ bitEncode (splitField raw).2)))
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.append_nil, List.reverse_reverse] using path
  · change n ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode raw).length
    simp only [List.append_nil, List.length_reverse] at hn
    simp [size_encode]
    have := size_left raw
    omega


end PnpFrames


/- Canonical bit-list operations used by bounded witness search. -/

namespace WitnessMachinePrimitives

open ComplexityTheory BitstringEncoding Turing StateTransition Function

/-- A Boolean followed by a bit list has the same encoding as their cons. -/
theorem isPolyTime_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let machine := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := machine.outputsFun }⟩

private def block (expand : Bool) (bit : Bool) : List Bool :=
  if expand then [false, bit, true] else [bit]

private def pushEncoded (read : Option Bool → Bool)
    (next : TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)) :
    TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .push true (fun _ => false) (.push true read (.push true (fun _ => true) next))

private abbrev blockMachine (expand : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ bit => bit) <|
      .branch Option.isSome
        (.pop false (fun _ bit => bit) <|
          .pop false (fun old _ => old) <|
            if expand then
              pushEncoded (fun _ => true) <|
                pushEncoded (fun bit => bit.getD false) <|
                  pushEncoded (fun _ => false) (.goto fun _ => ())
            else
              pushEncoded (fun bit => bit.getD false) (.goto fun _ => ()))
        .halt

private def blockCfg (expand : Bool) (label : Option Unit) (bit : Option Bool)
    (input output : List Bool) : (blockMachine expand).Cfg :=
  ⟨label, bit, fun stack => if stack then output else input⟩

private theorem blockCfg_ext (expand : Bool) {left right : (blockMachine expand).Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem blockStep (expand bit : Bool) (rest output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output) =
      some (blockCfg expand (some ()) (some bit) (bitEncode rest)
        (bitEncode (block expand bit) ++ output)) := by
  cases expand <;> apply congrArg some <;> apply blockCfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem blockStop (expand : Bool) (output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state [] output) =
      some (blockCfg expand none none [] output) := by
  apply congrArg some
  apply blockCfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem bitEncode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ ys) =
      (true :: x :: false :: bitEncode tail) ++ bitEncode ys
    rw [ih]
    rfl

private theorem blockRun (expand : Bool) (input output : List Bool) (state : Option Bool) :
    (flip bind (blockMachine expand).step)^[input.length + 1]
        (some (blockCfg expand (some ()) state (bitEncode input) output)) =
      some (blockCfg expand none none [] (bitEncode (input.reverse.flatMap (block expand)) ++ output)) := by
  induction input generalizing output state with
  | nil => exact blockStop expand output state
  | cons bit rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind (blockMachine expand).step)^[rest.length + 1]
      ((blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output)) = _
    rw [blockStep, ih, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      bitEncode_append, List.append_assoc]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (List.map id (bitEncode input))
    (some (List.map id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [List.map_id]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList (blockMachine expand) (bitEncode input) =
        blockCfg expand (some ()) none (bitEncode input) [] := by
      unfold initList blockCfg
      congr 1
      funext stack
      cases stack <;> rfl
    have hHalt (output : List Bool) : haltList (blockMachine expand) output =
        blockCfg expand none none [] output := rfl
    change (flip bind (blockMachine expand).step)^[input.length + 1]
      (some (initList (blockMachine expand) (bitEncode input))) =
      some (haltList (blockMachine expand) (bitEncode (input.reverse.flatMap (block expand))))
    rw [hInit, hHalt]
    simpa only [List.append_nil] using blockRun expand input [] none
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
        omega
    rw [hSize]
    omega

/-- Reversing an ordinary bit list is polynomial-time under the canonical encoding. -/
theorem isPolyTime_reverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have h (xs : List Bool) : xs.flatMap (block false) = xs := by
    induction xs with
    | nil => rfl
    | cons b rest ih => simp [block, ih]
  simpa only [h] using isPolyTime_block false

/-- Reframing a bit list as data, with reversed output order. -/
theorem isPolyTime_reverse_bitEncode :
    IsPolyTime (fun input : List Bool => (bitEncode input).reverse) := by
  have h (input : List Bool) : input.reverse.flatMap (block true) = (bitEncode input).reverse := by
    induction input with
    | nil => rfl
    | cons bit rest ih =>
      change (bit :: rest).reverse.flatMap (block true) =
        (true :: bit :: false :: bitEncode rest).reverse
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ih]
      simp only [block, if_true, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
  simpa only [h] using isPolyTime_block true


end WitnessMachinePrimitives


/- Binary addressing in the lexicographic truth-table stream. -/

namespace StreamingAddresses

def index (addr : List Bool) : ℕ :=
  addr.foldl (fun j b => 2*j + cond b 1 0) 0

private theorem fold_index (addr : List Bool) (a : ℕ) :
    addr.foldl (fun j b => 2*j + cond b 1 0) a = 2^addr.length * a + index addr := by
  induction addr generalizing a with
  | nil => simp [index]
  | cons b addr ih =>
    simp only [List.foldl_cons, List.length_cons, index, Nat.mul_zero, Nat.zero_add]
    rw [ih, ih, pow_succ]
    ring

theorem index_cons (b : Bool) (addr : List Bool) :
    index (b::addr) = 2^addr.length * cond b 1 0 + index addr := by
  simpa only [index, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using
    fold_index addr (cond b 1 0)

theorem address_bound (addr : List Bool) : index addr < 2^addr.length := by
  induction addr with
  | nil => decide
  | cons b addr ih =>
    cases b <;> simp [index_cons, pow_succ] <;> omega

theorem address_exists_unique (n i : ℕ) (hi : i < 2^n) :
    ∃! addr : List Bool, addr.length = n ∧ index addr = i := by
  induction n generalizing i with
  | zero =>
    have he : i = 0 := by simpa using hi
    subst i
    exact ⟨[], ⟨rfl, rfl⟩, fun _ h => List.length_eq_zero_iff.mp h.1⟩
  | succ n ih =>
    let bound := 2^n
    have htop : i < bound + bound := by simpa [bound, pow_succ, Nat.mul_two] using hi
    let b : Bool := decide (bound ≤ i)
    let j := i - bound * cond b 1 0
    have hj : j < bound := by
      by_cases high : bound ≤ i
      · simp [j,b,high]; omega
      · simp [j,b,high]; omega
    have hsum : i = bound * cond b 1 0 + j := by
      by_cases high : bound ≤ i
      · simp [j,b,high]
      · simp [j,b,high]
    obtain ⟨addr, ⟨hlen,hidx⟩, unique⟩ := ih _ hj
    refine ⟨b::addr, ⟨by simp [hlen], by rw [index_cons, hlen, hidx, ← hsum]⟩, ?_⟩
    intro other h
    cases other with
    | nil => simp at h
    | cons first tail =>
      have hlen' : tail.length = n := by simpa using h.1
      have hidx' := h.2
      rw [index_cons, hlen'] at hidx'
      have htail := address_bound tail
      rw [hlen'] at htail
      have hb : first = b := by
        cases first <;> simp [b, bound] at * <;> omega
      subst first
      apply congrArg (List.cons b)
      apply unique
      exact ⟨hlen', Nat.add_left_cancel (hidx'.trans hsum)⟩


/-- The address form of the merge query checks exactly the already-read positions.
    The lookup need only agree with its evaluator on the unique in-range addresses. -/
theorem earlier_disagreement_iff
    (n k : ℕ) (hk : k ≤ 2^n)
    (oldCode newCode : List Bool → Bool) (oldBit newBit : ℕ → Bool)
    (old_at : ∀ a : List Bool, a.length = n → oldBit (index a) = oldCode a)
    (new_at : ∀ a : List Bool, a.length = n → newBit (index a) = newCode a) :
    (∃ i < k, oldBit i ≠ newBit i) ↔
      ∃ a : List Bool, a.length = n ∧ index a < k ∧ oldCode a ≠ newCode a := by
  constructor
  · rintro ⟨i, hi, diff⟩
    obtain ⟨a, ⟨ha, index_a⟩, _⟩ := address_exists_unique n i (lt_of_lt_of_le hi hk)
    refine ⟨a, ha, index_a.symm ▸ hi, ?_⟩
    rw [← old_at a ha, ← new_at a ha, index_a]
    exact diff
  · rintro ⟨a, ha, before, diff⟩
    exact ⟨index a, before, by simpa only [old_at a ha, new_at a ha]⟩

end StreamingAddresses


/- A linear-time TM2 for the numeric value of a big-endian Boolean address. -/

namespace AddressMachine

open ComplexityTheory BitstringEncoding Turing Computability StateTransition Function

private def digit (n : ℕ) (b : Bool) : ℕ := 2 * n + cond b 1 0

private theorem encode_digit (n : ℕ) (b : Bool) :
    encodeNat (digit n b) =
      if (!(encodeNat n).isEmpty || b) then b :: encodeNat n else [] := by
  have hBit : digit n b = n.bit b := by cases b <;> simp [digit, Nat.bit]
  change encodeNum (Num.ofNat' (digit n b)) =
    if (!(encodeNum (Num.ofNat' n)).isEmpty || b) then b :: encodeNum (Num.ofNat' n) else []
  rw [hBit, Num.ofNat'_bit]
  cases h : Num.ofNat' n with
  | zero => cases b <;> rfl
  | pos p => cases p <;> cases b <;> rfl

private theorem encode_fold_bound (input : List Bool) (n : ℕ) :
    (encodeNat (input.foldl digit n)).length ≤ input.length + (encodeNat n).length := by
  induction input generalizing n with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (digit n b)).trans ?_
    rw [encode_digit]
    split <;> simp <;> omega

/-- The binary encoding needs at most one bit per input address bit. -/
theorem index_encodedLength_le (input : List Bool) :
    (encodeNat (StreamingAddresses.index input)).length ≤ input.length := by
  change (encodeNat (input.foldl digit 0)).length ≤ input.length
  have hz : (encodeNat 0).length = 0 := rfl
  simpa only [hz, Nat.add_zero] using encode_fold_bound input 0

/-- An inclusive counter needs room for the endpoint `2^n`, which has `n + 1` bits. -/
theorem counter_encodedLength_le (n k : ℕ) (h : k ≤ 2 ^ n) :
    (encodeNat k).length ≤ n + 1 := by
  have hk : k < 2 ^ (n + 1) := by
    have hPositive : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega
  obtain ⟨addr, ⟨hLen, hIndex⟩, _⟩ := StreamingAddresses.address_exists_unique (n + 1) k hk
  rw [← hIndex, ← hLen]
  exact index_encodedLength_le addr

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Bool
  initialState := (none, false)
  m _ :=
    .pop false (fun old bit => (bit, old.2)) <|
      .branch (fun s => s.1.isSome)
        (.pop false (fun old bit => (bit, old.2)) <|
          .pop false (fun old _ => old) <|
            .peek true (fun old top => (old.1, top.isSome)) <|
              .branch (fun s => s.2 || s.1.getD false)
                (.push true (fun s => s.1.getD false) (.goto fun _ => ()))
                (.goto fun _ => ()))
        (.load (fun _ => (none, false)) .halt)

private def cfg (label : Option Unit) (state : Option Bool × Bool) (input output : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun stack => if stack then output else input⟩

private theorem cfg_ext {left right : machine.Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private abbrev nextState (b : Bool) (output : List Bool) : Option Bool × Bool :=
  (some b, output.head?.isSome)

private theorem stepDigit (n : ℕ) (b : Bool) (rest : List Bool) (old : Option Bool × Bool) :
    machine.step (cfg (some ()) old (bitEncode (b :: rest)) (encodeNat n)) =
      some (cfg (some ()) (nextState b (encodeNat n)) (bitEncode rest) (encodeNat (digit n b))) := by
  rw [encode_digit]
  generalize encodeNat n = output
  cases output <;> cases b <;> apply congrArg some <;> apply cfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem stepStop (n : ℕ) (old : Option Bool × Bool) :
    machine.step (cfg (some ()) old [] (encodeNat n)) =
      some (cfg none machine.initialState [] (encodeNat n)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem run (input : List Bool) (n : ℕ) (state : Option Bool × Bool) :
    (flip bind machine.step)^[input.length + 1]
        (some (cfg (some ()) state (bitEncode input) (encodeNat n))) =
      some (cfg none machine.initialState [] (encodeNat (input.foldl digit n))) := by
  induction input generalizing n state with
  | nil => exact stepStop n state
  | cons bit rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (bitEncode (bit :: rest)) (encodeNat n))) = _
    rw [stepDigit]
    exact ih (digit n bit) _

/-- Canonical output is the ordinary little-endian numeral, with zero encoded by `[]`. -/
theorem isPolyTime_index : IsPolyTime StreamingAddresses.index := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (List.map id (bitEncode input))
    (some (List.map id (encodeNat (input.foldl digit 0)))) _
  simp only [List.map_id]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList machine (bitEncode input) =
        cfg (some ()) machine.initialState (bitEncode input) (encodeNat 0) := by
      apply cfg_ext
      · rfl
      · rfl
      · intro stack
        cases stack <;> rfl
    have hHalt (output : List Bool) : haltList machine output =
        cfg none machine.initialState [] output := rfl
    change (flip bind machine.step)^[input.length + 1]
      (some (initList machine (bitEncode input))) =
      some (haltList machine (encodeNat (input.foldl digit 0)))
    rw [hInit, hHalt]
    exact run input 0 machine.initialState
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
        omega
    rw [hSize]
    omega


end AddressMachine


/- A linear-time transducer from canonical naturals to big-endian bit lists. -/

namespace CounterMachine

open ComplexityTheory BitstringEncoding Computability Turing StateTransition Function

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ bit => bit) <|
      .branch Option.isSome
        (.push true (fun _ => false) <|
          .push true (fun bit => bit.getD false) <|
            .push true (fun _ => true) (.goto fun _ => ()))
        .halt

private def cfg (label : Option Unit) (state : Option Bool) (input output : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun stack => if stack then output else input⟩

private theorem cfg_ext {left right : machine.Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem step_bit (b : Bool) (rest output : List Bool) (state : Option Bool) :
    machine.step (cfg (some ()) state (b :: rest) output) =
      some (cfg (some ()) (some b) rest (true :: b :: false :: output)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem step_stop (output : List Bool) (state : Option Bool) :
    machine.step (cfg (some ()) state [] output) = some (cfg none none [] output) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem encode_snoc (xs : List Bool) (b : Bool) :
    bitEncode (xs ++ [b]) = bitEncode xs ++ [true, b, false] := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ [b]) =
      (true :: x :: false :: bitEncode tail) ++ [true, b, false]
    rw [ih]
    rfl

private theorem run (input output : List Bool) (state : Option Bool) :
    (flip bind machine.step)^[input.length + 1] (some (cfg (some ()) state input output)) =
      some (cfg none none [] (bitEncode input.reverse ++ output)) := by
  induction input generalizing output state with
  | nil => exact step_stop output state
  | cons b rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (b :: rest) output)) = _
    rw [step_bit, ih, List.reverse_cons, encode_snoc, List.append_assoc]
    rfl

/-- Convert a canonical natural to its minimal big-endian bit list. -/
theorem isPolyTime_reverse_bitEncode_nat :
    IsPolyTime (fun k : ℕ => (bitEncode k).reverse) := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (List.map id (bitEncode input))
    (some (List.map id (bitEncode (bitEncode input).reverse))) _
  simp only [List.map_id]
  refine ⟨⟨(bitEncode input).length + 1, ?_⟩, ?_⟩
  · have hInit : initList machine (bitEncode input) =
        cfg (some ()) none (bitEncode input) [] := by
      apply cfg_ext
      · rfl
      · rfl
      · intro stack
        cases stack <;> rfl
    have hHalt (output : List Bool) : haltList machine output =
        cfg none none [] output := rfl
    change (flip bind machine.step)^[(bitEncode input).length + 1]
      (some (initList machine (bitEncode input))) =
      some (haltList machine (bitEncode (bitEncode input).reverse))
    rw [hInit, hHalt]
    simpa only [List.append_nil] using run (bitEncode input) [] none
  · change (bitEncode input).length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, le_refl]

private theorem index_snoc (xs : List Bool) (b : Bool) :
    StreamingAddresses.index (xs ++ [b]) = 2 * StreamingAddresses.index xs + cond b 1 0 := by
  simp [StreamingAddresses.index, List.foldl_append]

private theorem index_pos (p : PosNum) :
    StreamingAddresses.index (encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons, index_snoc, ih, cond_false, Nat.add_zero,
      PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons, index_snoc, ih, cond_true, PosNum.cast_bit1,
      two_mul]

/-- The big-endian interpretation recovers the input counter exactly. -/
theorem index_reverse_bitEncode_nat (k : ℕ) :
    StreamingAddresses.index (bitEncode k).reverse = k := by
  change StreamingAddresses.index (encodeNum (k : Num)).reverse = k
  calc
    _ = ((k : Num) : ℕ) := by
      cases (k : Num) with
      | zero => rfl
      | pos p => exact index_pos p
    _ = k := Num.to_of_nat k

/-- Padding the minimal address with zeros preserves its index and fills its width. -/
theorem leftPad_reverse_bitEncode_nat (k width : ℕ) (h : (bitEncode k).length ≤ width) :
    let addr := List.replicate (width - (bitEncode k).length) false ++ (bitEncode k).reverse
    addr.length = width ∧ StreamingAddresses.index addr = k := by
  have hPad (n : ℕ) (xs : List Bool) :
      StreamingAddresses.index (List.replicate n false ++ xs) = StreamingAddresses.index xs := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, StreamingAddresses.index_cons, ih]
  dsimp only
  constructor
  · simp only [List.length_append, List.length_replicate, List.length_reverse]
    omega
  · rw [hPad, index_reverse_bitEncode_nat]

private abbrev tailMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt))

private theorem tail_step (input : List Bool) :
    tailMachine.step (initList tailMachine (bitEncode input)) =
      some (haltList tailMachine (bitEncode input.tail)) := by
  cases input with
  | nil => rfl
  | cons b rest => rfl

/-- Drop a tagged bit from a canonically encoded list in one transition. -/
theorem isPolyTime_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (List.map id (bitEncode input))
    (some (List.map id (bitEncode input.tail))) _
  simp only [List.map_id, Polynomial.eval_one]
  refine ⟨⟨1, tail_step input⟩, Nat.le_refl 1⟩


end CounterMachine


/- A total, polynomial-time codec for three raw bit-list fields. -/

namespace StreamingPayload

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open PnpBitLists PnpFrames WitnessMachinePrimitives

abbrev Payload := List Bool × List Bool × List Bool

def encode (q : Payload) : List Bool :=
  bitEncode q.1 ++ [false] ++ bitEncode q.2.1 ++ [false] ++ bitEncode q.2.2

def decode (q : List Bool) : Payload :=
  ((splitField q).1, (splitField (splitField q).2).1,
    (splitField (splitField (splitField q).2).2).1)

theorem decode_encode (a b c : List Bool) : decode (encode (a,b,c)) = (a,b,c) := by
  unfold decode encode
  dsimp only
  simp only [List.append_assoc, List.singleton_append]
  have first : splitField (bitEncode a ++ (false :: bitEncode b ++ false :: bitEncode c)) =
      (a, bitEncode b ++ false :: bitEncode c) := split_encoded a _
  rw [first]
  simp only [Prod.fst, Prod.snd]
  have second : splitField (bitEncode b ++ false :: bitEncode c) = (b, bitEncode c) :=
    split_encoded b _
  rw [second]
  simp only [Prod.fst, Prod.snd, split_encoded_end]

theorem bitEncode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    rw [bitEncode_list_bool_cons]
    simp only [List.length_cons, ih]
    omega

theorem encode_length (a b c : List Bool) :
    (encode (a,b,c)).length = 3*a.length + 3*b.length + 3*c.length + 2 := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, bitEncode_length]
  omega

theorem isPolyTime_bitEncode : IsPolyTime (bitEncode : List Bool → List Bool) := by
  simpa only [List.reverse_reverse, Function.comp_apply] using
    (isPolyTime_comp' isPolyTime_reverse isPolyTime_reverse_bitEncode)

theorem isPolyTime_encode : IsPolyTime encode := by
  have a : IsPolyTime (fun q : Payload => bitEncode q.1) :=
    isPolyTime_comp' isPolyTime_bitEncode isPolyTime_fst
  have b : IsPolyTime (fun q : Payload => bitEncode q.2.1) :=
    isPolyTime_comp' isPolyTime_bitEncode (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have c : IsPolyTime (fun q : Payload => bitEncode q.2.2) :=
    isPolyTime_comp' isPolyTime_bitEncode (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have append {f g : Payload → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun q => f q ++ g q) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hf hg)
  have marker : IsPolyTime (fun _ : Payload => [false]) := isPolyTime_const [false]
  have h := append (append (append (append a marker) b) marker) c
  change IsPolyTime (fun q : Payload => bitEncode q.1 ++ [false] ++
    bitEncode q.2.1 ++ [false] ++ bitEncode q.2.2)
  simpa only [encode, List.append_assoc] using h

theorem isPolyTime_decode : IsPolyTime decode := by
  have rest : IsPolyTime (fun q : List Bool => (splitField q).2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_splitField
  have second : IsPolyTime (fun q : List Bool => splitField (splitField q).2) :=
    isPolyTime_comp' isPolyTime_splitField rest
  have third : IsPolyTime (fun q : List Bool => splitField (splitField (splitField q).2).2) :=
    isPolyTime_comp' isPolyTime_splitField (isPolyTime_comp' isPolyTime_snd second)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_fst isPolyTime_splitField)
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst second)
      (isPolyTime_comp' isPolyTime_fst third))

theorem isPolyTime_nonempty : IsPolyTime (fun l : List Bool => !l.isEmpty) := by
  have h := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_const (0 : ℕ)) BoundedWitness.time_length)
  convert h using 1
  funext l
  cases l <;> simp


end StreamingPayload


/- Polynomial-time numerical and Boolean wrappers for streaming witness search. -/

namespace StreamingNumbers

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib StreamingAddresses

theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := BoundedWitness.time_length

theorem time_not : IsPolyTime Bool.not := BoundedWitness.isPolyTime_not

theorem time_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> rfl

theorem time_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' time_not isPolyTime_snd)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem time_nat_eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have notLess : IsPolyTime (fun p : ℕ × ℕ => !decide (p.1 < p.2)) :=
    isPolyTime_comp' time_not isPolyTime_natLt
  have notGreater : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 < p.1)) :=
    isPolyTime_comp' (f := Prod.swap) (g := fun p : ℕ × ℕ => !decide (p.1 < p.2))
      notLess isPolyTime_swap
  have both := isPolyTime_comp' time_and (isPolyTime_pair notLess notGreater)
  convert both using 1
  funext p
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with left | equal | right
  · simp [left, left.ne]
  · subst b
    simp
  · simp [right, right.ne.symm]

/-- Unary certificate budget for the streaming compression predicate. -/
def budget (u : List Bool) : List Bool := List.replicate ((u.length + 1) ^ 4) false

theorem time_budget : IsPolyTime budget := by
  unfold budget
  convert isPolyTime_unaryPoly ((Polynomial.X + 1) ^ 4) using 1
  funext u
  simp [Polynomial.eval_pow, Polynomial.eval_add]

/-- Advance a stream counter and return it in minimal big-endian order. -/
def nextCounter (w : List Bool) : List Bool := (bitEncode (index w + 1)).reverse

theorem time_nextCounter : IsPolyTime nextCounter := by
  unfold nextCounter
  have successor : IsPolyTime (fun w : List Bool => Nat.succ (index w)) :=
    isPolyTime_comp' (f := index) (g := Nat.succ) isPolyTime_natSucc AddressMachine.isPolyTime_index
  exact isPolyTime_comp' (f := fun w : List Bool => Nat.succ (index w))
    (g := fun n : ℕ => (bitEncode n).reverse) CounterMachine.isPolyTime_reverse_bitEncode_nat successor


end StreamingNumbers


/- Correctness of one-pass compression with a bounded family of descriptions. -/

namespace StreamingDescriptions

variable {Code : Type}

def fits (read : Code → ℕ → Bool) (xs : List Bool) (c : Code) : Prop :=
  ∀ i, i < xs.length → xs[i]? = some (read c i)

private theorem fits_snoc (read : Code → ℕ → Bool) (xs : List Bool) (b : Bool) (c : Code) :
    fits read (xs ++ [b]) c ↔ fits read xs c ∧ read c xs.length = b := by
  unfold fits
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← List.getElem?_append_left hi (l₂ := [b])]
      exact h i (by simp; omega)
    · have hlast := h xs.length (by simp)
      simpa [List.getElem?_append_right (le_refl xs.length)] using hlast.symm
  · rintro ⟨hp, hb⟩ i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem?_append_left hi']
      exact hp i hi'
    · have he : i = xs.length := by simpa using (show i = xs.length by simp at hi; omega)
      subst i
      rw [List.getElem?_append_right (by rfl)]
      simp [hb]

/-- Extension uses only a description of the old prefix, its length, and the next bit.
    A code is admissible when it fits the given description budget. -/
theorem streaming_correct
    (read : Code → ℕ → Bool) (admissible : Code → Prop)
    (start : Code) (hstart : admissible start)
    (extend : Code → ℕ → Bool → Option Code)
    (limit : ℕ)
    (correct : ∀ c k b, k < limit →
      (∀ d, extend c k b = some d →
        admissible d ∧ (∀ i < k, read d i = read c i) ∧ read d k = b) ∧
      ((∃ d, admissible d ∧ (∀ i < k, read d i = read c i) ∧ read d k = b) →
        (extend c k b).isSome)) :
    let run := fun xs : List Bool =>
      xs.foldl (fun (s : ℕ × Option Code) b => (s.1+1, s.2.bind (fun c => extend c s.1 b)))
        (0, some start)
    ∀ xs : List Bool, xs.length ≤ limit →
      (run xs).1 = xs.length ∧
      (∀ c, (run xs).2 = some c → admissible c ∧ fits read xs c) ∧
      ((∃ c, admissible c ∧ fits read xs c) ↔ (run xs).2.isSome) := by
  dsimp
  intro xs
  induction xs using List.reverseRecOn with
  | nil => simp [fits, hstart, show ∃ c, admissible c from ⟨start, hstart⟩]
  | append_singleton xs b ih =>
    intro bound
    have inside : xs.length < limit := by simp only [List.length_append, List.length_singleton] at bound; omega
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    let state := xs.foldl
      (fun (s : ℕ × Option Code) b => (s.1+1, s.2.bind (fun c => extend c s.1 b)))
      (0, some start)
    have passed := ih inside.le
    change state.1 = xs.length ∧ _ at passed
    obtain ⟨hlen, hsound, hcomplete⟩ := passed
    change state.1 + 1 = xs.length + 1 ∧ _ ∧ _
    rw [hlen]
    refine ⟨rfl, ?_, ?_⟩
    · intro d hd
      obtain ⟨c, hc, hcd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, hfit⟩ := hsound c hc
      obtain ⟨ha, hold, hb⟩ := (correct c xs.length b inside).1 d hcd
      refine ⟨ha, (fits_snoc read xs b d).mpr ⟨fun i hi => ?_,hb⟩⟩
      rw [hold i hi]
      exact hfit i hi
    · constructor
      · rintro ⟨d, ha, hd⟩
        obtain ⟨hp, hb⟩ := (fits_snoc read xs b d).mp hd
        have hs := hcomplete.mp ⟨d, ha, hp⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
        have hfit := (hsound c hc).2
        have he : ∀ i < xs.length, read d i = read c i :=
          fun i hi => Option.some.inj ((hp i hi).symm.trans (hfit i hi))
        have hn := (correct c xs.length b inside).2 ⟨d, ha, he, hb⟩
        simpa [hc] using hn
      · intro h
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨c, hc, hcd⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, hfit⟩ := hsound c hc
        obtain ⟨ha, hold, hb⟩ := (correct c xs.length b inside).1 d hcd
        refine ⟨d,ha,(fits_snoc read xs b d).mpr ⟨fun i hi => ?_, hb⟩⟩
        rw [hold i hi]
        exact hfit i hi


end StreamingDescriptions


/- Size bounds for a stream state holding the arity, a binary counter and one code. -/

namespace StreamingState

open BitstringEncoding Computability

private theorem positive_length (p : PosNum) :
    2 ^ (encodePosNum p).length ≤ 2 * (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 p ih =>
    simp only [encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit0]
    omega
  | bit1 p ih =>
    simp only [encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit1]
    omega

private theorem num_length (u : Num) : 2 ^ (encodeNum u).length ≤ 2 * (u : ℕ) + 1 := by
  cases u with
  | zero => decide
  | pos p => exact (positive_length p).trans (Nat.le_succ _)

theorem counter_bits (n k : ℕ) (h : k ≤ 2^n) : (bitEncode k).length ≤ n + 1 := by
  have hbound : 2 ^ (bitEncode k).length ≤ 2*k+1 := by
    simpa [bitEncode, toEncoding, encodeNat] using num_length (k : Num)
  by_contra! tooMany
  have lower : 2^(n+2) ≤ 2 ^ (bitEncode k).length := by
    gcongr <;> omega
  rw [pow_succ', pow_succ'] at lower
  have pos : 0 < 2^n := by positivity
  omega

private theorem list_bits (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs retained =>
    change (true :: b :: false :: bitEncode xs).length = _
    simp only [List.length_cons, retained]
    omega

abbrev State := List Bool × ℕ × Bool × List Bool

theorem encoded_state (arity code : List Bool) (counter : ℕ) (live : Bool) :
    (bitEncode ((arity, counter, live, code) : State)).length =
      6 * arity.length + 2 * (bitEncode counter).length + 3 * code.length + 5 := by
  change (delimit (bitEncode arity) ++ (delimit (bitEncode counter) ++
    (delimit (bitEncode live) ++ bitEncode code))).length = _
  have one : (bitEncode live).length = 1 := rfl
  simp only [List.length_append, length_delimit, list_bits, one]
  omega

theorem uniform_bound (arity code : List Bool) (counter : ℕ) (live : Bool)
    (range : counter ≤ 2^arity.length) (short : code.length ≤ (arity.length+1)^4) :
    (bitEncode ((arity, counter, live, code) : State)).length ≤ (arity.length+1)^12+12 := by
  rw [encoded_state]
  have count := counter_bits arity.length counter range
  let m := arity.length + 1
  change 6*arity.length + 2*(bitEncode counter).length + 3*code.length + 5 ≤ m^12 + 12
  change code.length ≤ m^4 at short
  by_cases small : arity.length = 0
  · have hm : m = 1 := by simp [m, small]
    rw [hm] at short ⊢
    norm_num at short ⊢
    omega
  · have mlarge : 2 ≤ m := by dsimp [m]; omega
    have h13 : 13 ≤ m^8 := by
      exact (by decide : 13 ≤ 2^8).trans (Nat.pow_le_pow_left mlarge 8)
    have hm : m ≤ m^4 := by
      exact Nat.le_pow (by decide : 0 < 4)
    have hpow : 13*m^4 ≤ m^12 := by
      rw [show 12 = 8+4 by decide, pow_add]
      exact Nat.mul_le_mul_right (m^4) h13
    have hmEq : m = arity.length + 1 := rfl
    omega


end StreamingState


/- A bounded search query for testing agreement with the processed truth-table prefix. -/

namespace StreamingMerge

open StreamingAddresses

/-- A counterexample address is short and precedes the current position. -/
def disagreement (eval : (List Bool × List Bool) → Bool)
    (n k : ℕ) (oldCode newCode addr : List Bool) : Bool :=
  decide (addr.length = n) && decide (index addr < k) &&
    !(eval (oldCode,addr) == eval (newCode,addr))

theorem disagreement_spec (eval : (List Bool × List Bool) → Bool)
    (arity oldCode newCode : List Bool) (k : ℕ)
    (oldBit newBit : ℕ → Bool) (hk : k ≤ 2^arity.length)
    (old_at : ∀ a : List Bool, a.length = arity.length → oldBit (index a) = eval (oldCode,a))
    (new_at : ∀ a : List Bool, a.length = arity.length → newBit (index a) = eval (newCode,a)) :
    (∃ a : List Bool, a.length ≤ arity.length ∧
      disagreement eval arity.length k oldCode newCode a = true) ↔
      ∃ i < k, oldBit i ≠ newBit i := by
  rw [earlier_disagreement_iff _ _ hk _ _ _ _ old_at new_at]
  constructor
  · rintro ⟨a, _, good⟩
    simp [disagreement] at good
    exact ⟨a,good.1.1,good.1.2,good.2⟩
  · rintro ⟨a, length, before, bad⟩
    exact ⟨a,length.le,by simp [disagreement, length, before, bad]⟩

/-- Test a replacement code using one bounded disagreement search. At the correct
column, checking the incoming bit and ruling out earlier disagreement is sufficient. -/
theorem replacement_spec (eval : (List Bool × List Bool) → Bool)
    (arity oldCode newCode here result : List Bool) (k : ℕ) (nextBit : Bool)
    (oldBit newBit : ℕ → Bool) (inside : k < 2^arity.length)
    (here_length : here.length = arity.length) (here_index : index here = k)
    (old_at : ∀ a : List Bool, a.length = arity.length → oldBit (index a) = eval (oldCode,a))
    (new_at : ∀ a : List Bool, a.length = arity.length → newBit (index a) = eval (newCode,a))
    (search : result = [] ↔ ¬ ∃ a : List Bool, a.length ≤ arity.length ∧
      disagreement eval arity.length k oldCode newCode a = true) :
    (result = [] ∧ eval (newCode,here) = nextBit) ↔
      (∀ i < k, newBit i = oldBit i) ∧ newBit k = nextBit := by
  rw [search, disagreement_spec eval arity oldCode newCode k oldBit newBit inside.le old_at new_at,
    ← new_at here here_length, here_index]
  simp only [not_exists, not_and, not_not]
  constructor
  · rintro ⟨agree, bit⟩
    exact ⟨fun i h => (agree i h).symm, bit⟩
  · rintro ⟨agree, bit⟩
    exact ⟨fun i h => (agree i h).symm, bit⟩


end StreamingMerge


/- Transport from mathematical prefix states to the streaming reduction's bit-list machine. -/

namespace StreamingCore

open StreamingAddresses StreamingDescriptions
open BitstringEncoding

abbrev Evaluator := (List Bool × List Bool) → Bool

def word (u : List Bool) (counter : ℕ) (code : List Bool) : List Bool :=
  StreamingPayload.encode (u, (bitEncode counter).reverse, code)

noncomputable def referenceAddress (n k : ℕ) : List Bool :=
  if hk : k < 2^n then Classical.choose (address_exists_unique n k hk) else []

theorem reference_spec (n k : ℕ) (inside : k < 2^n) :
    (referenceAddress n k).length = n ∧ index (referenceAddress n k) = k := by
  simp only [referenceAddress, dif_pos inside]
  exact (Classical.choose_spec (address_exists_unique n k inside)).1

theorem reference_unique (n : ℕ) (addr : List Bool) (length : addr.length = n) :
    referenceAddress n (index addr) = addr := by
  have inside : index addr < 2^n := length ▸ address_bound addr
  rw [referenceAddress, dif_pos inside]
  exact ((Classical.choose_spec (address_exists_unique n _ inside)).2 addr ⟨length,rfl⟩).symm

noncomputable def readAt (eval : Evaluator) (n : ℕ) (code : List Bool) (k : ℕ) : Bool :=
  eval (code, referenceAddress n k)

theorem readAt_address (eval : Evaluator) (n : ℕ) (code addr : List Bool)
    (length : addr.length = n) :
    readAt eval n code (index addr) = eval (code, addr) := by
  simp only [readAt, reference_unique n addr length]

def small (u code : List Bool) : Prop := code.length ≤ (u.length+1)^4

theorem word_bound (u code : List Bool) (k : ℕ) (within : k ≤ 2^u.length) (fits : small u code) :
    (word u k code).length ≤ (u.length+1)^12+12 := by
  unfold word
  rw [StreamingPayload.encode_length]
  simp only [List.length_reverse]
  have count := StreamingState.counter_bits _ _ within
  have accepted : code.length ≤ (u.length+1)^4 := fits
  let m := u.length+1
  change 3*u.length + 3*(bitEncode k).length + 3*code.length + 2 ≤ m^12+12
  change code.length ≤ m^4 at accepted
  by_cases zero : u.length = 0
  · have hm : m = 1 := by simp [m, zero]
    rw [hm] at accepted ⊢
    norm_num at accepted ⊢
    omega
  · have hm2 : 2 ≤ m := by dsimp [m]; omega
    have mp4 : m ≤ m^4 := Nat.le_pow (by decide : 0 < 4)
    have h13 : 13 ≤ m^8 := (by decide : 13 ≤ 2^8).trans (Nat.pow_le_pow_left hm2 8)
    have hpow : 13*m^4 ≤ m^12 := by
      rw [show 12 = 8+4 by decide, pow_add]
      exact Nat.mul_le_mul_right (m^4) h13
    have hm : m = u.length+1 := rfl
    omega

private def serialize (u : List Bool) (state : ℕ × Option (List Bool)) : List Bool :=
  state.2.elim [] (word u state.1)

private def typedStep (extend : List Bool → ℕ → Bool → Option (List Bool))
    (s : ℕ × Option (List Bool)) (bit : Bool) : ℕ × Option (List Bool) :=
  (s.1+1, s.2.bind (fun c => extend c s.1 bit))

theorem outputs_fit (eval : Evaluator) (u xs code : List Bool) (length : xs.length = 2^u.length) :
    fits (readAt eval u.length) xs code ↔
      ∀ addr : List Bool, addr.length = u.length →
        eval (code,addr) = (xs[index addr]?).getD false := by
  constructor
  · intro matched addr alen
    have hi : index addr < xs.length := by rw [length, ← alen]; exact address_bound addr
    rw [matched _ hi, readAt_address eval _ code addr alen]
    rfl
  · intro outputs i hi
    have hi' : i < 2^u.length := length ▸ hi
    let a := referenceAddress u.length i
    have address := reference_spec u.length i hi'
    have hi'' : index a = i := address.2
    have hv := outputs a address.1
    rw [hi''] at hv
    have defined : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    rw [defined, Option.getD_some] at hv
    change xs[i]? = some (eval (code,a))
    rw [defined, hv]

/-- The exact size and recognition clauses of H2 follow from the updater contract. -/
theorem certify_stream (eval : Evaluator)
    (init : List Bool → List Bool) (step : (List Bool × Bool) → List Bool)
    (result : List Bool → Bool)
    (extend : List Bool → List Bool → ℕ → Bool → Option (List Bool))
    (init_spec : ∀ u, init u = word u 0 [])
    (dead_step : ∀ bit, step ([],bit) = [])
    (live_step : ∀ u code k bit, step (word u k code,bit) =
      (extend u code k bit).elim [] (word u (k+1)))
    (dead_result : result [] = false)
    (live_result : ∀ u k c, result (word u k c) = true)
    (extend_spec : ∀ u c k bit, k < 2^u.length →
      (∀ d, extend u c k bit = some d →
        small u d ∧
        (∀ i < k, readAt eval u.length d i = readAt eval u.length c i) ∧
        readAt eval u.length d k = bit) ∧
      ((∃ d, small u d ∧
        (∀ i < k, readAt eval u.length d i = readAt eval u.length c i) ∧
        readAt eval u.length d k = bit) → (extend u c k bit).isSome)) :
    ∀ u xs : List Bool, xs.length ≤ 2^u.length →
      (xs.foldl (fun s b => step (s,b)) (init u)).length ≤ (u.length+1)^12+12 ∧
      (xs.length = 2^u.length →
        (result (xs.foldl (fun s b => step (s,b)) (init u)) = true ↔
          ∃ c, small u c ∧ ∀ addr : List Bool, addr.length = u.length →
            eval (c,addr) = (xs[index addr]?).getD false)) := by
  intro u xs length
  let model := fun xs : List Bool => xs.foldl (typedStep (extend u)) (0,some [])
  have representation : ∀ ys : List Bool,
      ys.foldl (fun s b => step (s,b)) (init u) = serialize u (model ys) := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil => exact init_spec u
    | append_singleton ys b ih =>
      have hmodel : model (ys ++ [b]) = typedStep (extend u) (model ys) b := by
        simp [model, List.foldl_append]
      rw [hmodel, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih]
      generalize model ys = s
      rcases s with ⟨k, flag⟩
      cases flag with
      | none => simpa [serialize, typedStep] using dead_step b
      | some c => simpa [serialize, typedStep] using live_step u c k b
  have valid := streaming_correct (readAt eval u.length) (small u) []
    (by simp [small]) (extend u) (2^u.length) (extend_spec u) xs length
  change (model xs).1 = xs.length ∧ _ at valid
  obtain ⟨steps, sound, complete⟩ := valid
  change (∃ c, small u c ∧ fits (readAt eval u.length) xs c) ↔
    (model xs).2.isSome at complete
  rw [representation]
  constructor
  · cases flag : (model xs).2 with
    | none => simp [serialize, flag]
    | some c =>
      simp only [serialize, flag, Option.elim_some]
      exact word_bound u c _ (steps.symm ▸ length) (sound c flag).1
  · intro full
    have live : result (serialize u (model xs)) = true ↔ (model xs).2.isSome := by
      cases flag : (model xs).2 with
      | none => simp [serialize, flag, dead_result]
      | some c => simp [serialize, flag, live_result]
    rw [live, ← complete]
    exact exists_congr (fun c => and_congr_right (fun _ => outputs_fit eval u xs c full))


end StreamingCore


/- The three bounded queries used by the streaming updater. -/

namespace StreamingQueries

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open StreamingPayload StreamingAddresses StreamingCore StreamingMerge StreamingNumbers

structure Program (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  run : α → β
  time : IsPolyTime run

namespace Program

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def map (g : Program β γ) (f : Program α β) : Program α γ :=
  ⟨fun a => g.run (f.run a), isPolyTime_comp' g.time f.time⟩

def zip (f : Program α β) (g : Program α γ) : Program α (β × γ) :=
  ⟨fun a => (f.run a, g.run a), isPolyTime_pair f.time g.time⟩

def select (test : Program α Bool) (yes no : Program α β) : Program α β :=
  ⟨fun a => if test.run a then yes.run a else no.run a,
    isPolyTime_ite test.time yes.time no.time⟩

def first : Program (α × β) α := ⟨Prod.fst, isPolyTime_fst⟩
def second : Program (α × β) β := ⟨Prod.snd, isPolyTime_snd⟩
def identity : Program α α := ⟨id, isPolyTime_id⟩
def constant (c : β) : Program α β := ⟨fun _ => c, isPolyTime_const c⟩

def both (f g : Program α Bool) : Program α Bool :=
  map ⟨fun p : Bool × Bool => p.1 && p.2, time_and⟩ (zip f g)

def negate (f : Program α Bool) : Program α Bool :=
  map ⟨Bool.not, time_not⟩ f

end Program

abbrev Input := List Bool × List Bool

def natEq : Program (ℕ × ℕ) Bool := ⟨fun p => decide (p.1 = p.2), time_nat_eq⟩
def natLt : Program (ℕ × ℕ) Bool := ⟨fun p => decide (p.1 < p.2), isPolyTime_natLt⟩
def boolEq : Program (Bool × Bool) Bool := ⟨fun p => p.1 == p.2, time_bool_eq⟩
def measure : Program (List Bool) ℕ := ⟨List.length, time_length⟩
def fromBits : Program (List Bool) ℕ := ⟨index, AddressMachine.isPolyTime_index⟩
def encodeP : Program Payload (List Bool) := ⟨encode,isPolyTime_encode⟩
def decodeP : Program (List Bool) Payload := ⟨decode,isPolyTime_decode⟩
def nonempty : Program (List Bool) Bool := ⟨fun l => !l.isEmpty,isPolyTime_nonempty⟩
def tailP : Program (List Bool) (List Bool) := ⟨List.tail,CounterMachine.isPolyTime_tail⟩
def increment : Program (List Bool) (List Bool) := ⟨nextCounter,time_nextCounter⟩
def reserve : Program (List Bool) (List Bool) := ⟨budget,time_budget⟩

def tag : Program Bool (List Bool) :=
  Program.select Program.identity (Program.constant [true]) (Program.constant [])

def pack {α : Type} [BitstringEncoding α] (a b c : Program α (List Bool)) : Program α (List Bool) :=
  encodeP.map (a.zip (b.zip c))

def out1 {α : Type} [BitstringEncoding α] (p : Program α Payload) : Program α (List Bool) :=
  Program.first.map p

def out2 {α : Type} [BitstringEncoding α] (p : Program α Payload) : Program α (List Bool) :=
  Program.first.map (Program.second.map p)

def out3 {α : Type} [BitstringEncoding α] (p : Program α Payload) : Program α (List Bool) :=
  Program.second.map (Program.second.map p)

def fields : Program Input Payload := decodeP.map Program.first

/-- The address search uses the state packet itself as its input query. -/
def addressTest : Program Input Bool :=
  let addr : Program Input (List Bool) := Program.second
  let lengthMatches := natEq.map ((measure.map addr).zip (measure.map (out1 fields)))
  let indexMatches := natEq.map ((fromBits.map addr).zip (fromBits.map (out2 fields)))
  lengthMatches.both indexMatches

theorem addressTest_word (u c a : List Bool) (k : ℕ) :
    addressTest.run (word u k c,a) = true ↔ a.length = u.length ∧ index a = k := by
  change (decide (a.length = (decode (word u k c)).1.length) &&
    decide (index a = index (decode (word u k c)).2.1)) = true ↔ _
  simp [word, decode_encode, CounterMachine.index_reverse_bitEncode_nat]

/-- Query fields are arity, counter, and a nested pair of codes. -/
def badQuery (u w c d : List Bool) : List Bool :=
  encode (u,w,encode (c,d,[]))

def badTest (eval : Program Input Bool) : Program Input Bool :=
  let addr : Program Input (List Bool) := Program.second
  let codes := decodeP.map (out3 fields)
  let old := eval.map ((out1 codes).zip addr)
  let new := eval.map ((out2 codes).zip addr)
  let lengthMatches := natEq.map ((measure.map addr).zip (measure.map (out1 fields)))
  let before := natLt.map ((fromBits.map addr).zip (fromBits.map (out2 fields)))
  (lengthMatches.both before).both ((boolEq.map (old.zip new)).negate)

set_option maxHeartbeats 800000 in
theorem badTest_query (eval : Program Input Bool) (u c d a : List Bool) (k : ℕ) :
    (badTest eval).run (badQuery u (bitEncode k).reverse c d,a) =
      disagreement eval.run u.length k c d a := by
  let q := badQuery u (bitEncode k).reverse c d
  change ((decide (a.length = (decode q).1.length) &&
    decide (index a < index (decode q).2.1)) &&
    !(eval.run ((decode (decode q).2.2).1,a) == eval.run ((decode (decode q).2.2).2.1,a))) = _
  simp only [q,badQuery,decode_encode,CounterMachine.index_reverse_bitEncode_nat,disagreement,
    Bool.and_assoc]

/-- Query fields are arity, counter, and a nested triple containing the old code,
the current address, and a nonempty marker exactly when the new bit is true. -/
def mergeQuery (u w c a : List Bool) (b : Bool) : List Bool :=
  encode (u,w,encode (c,a,if b then [true] else []))

def mergeTest (eval : Program Input Bool) (findBad : Program Input (List Bool)) : Program Input Bool :=
  let new : Program Input (List Bool) := Program.second
  let detail := decodeP.map (out3 fields)
  let input := pack (out1 fields) (out2 fields)
    (pack (out1 detail) new (Program.constant []))
  let reduced := findBad.map (input.zip (out1 fields))
  let oldAgrees := (nonempty.map reduced).negate
  let actual := eval.map (new.zip (out2 detail))
  let expected := nonempty.map (out3 detail)
  oldAgrees.both (boolEq.map (actual.zip expected))

set_option maxHeartbeats 800000 in
theorem mergeTest_query (eval : Program Input Bool) (findBad : Program Input (List Bool))
    (u c a d : List Bool) (k : ℕ) (b : Bool) :
    (mergeTest eval findBad).run (mergeQuery u (bitEncode k).reverse c a b,d) = true ↔
      findBad.run (badQuery u (bitEncode k).reverse c d,u) = [] ∧ eval.run (d,a) = b := by
  let q := mergeQuery u (bitEncode k).reverse c a b
  let detail := decode (decode q).2.2
  change ((!(!(findBad.run (encode ((decode q).1, (decode q).2.1, encode (detail.1,d,[])),
      (decode q).1)).isEmpty)) &&
    (eval.run (d,detail.2.1) == !detail.2.2.isEmpty)) = true ↔ _
  cases b <;> simp [q,detail,mergeQuery,badQuery,decode_encode]


end StreamingQueries


/- The one-pass recognition algorithm under uniform bounded witness search. -/

namespace StreamingMachine

open ComplexityTheory BitstringEncoding
open StreamingAddresses StreamingCore StreamingPayload StreamingQueries StreamingNumbers
open StreamingMerge

abbrev Searcher := Program Input (List Bool)

def Correct (test : Input → Bool) (find : Input → List Bool) : Prop :=
  ∀ x budget : List Bool,
    (find (x,budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ test (x,w) = true) ∧
    (find (x,budget) ≠ [] → ∃ w : List Bool, w.length ≤ budget.length ∧
      test (x,w) = true ∧ find (x,budget) = true :: w)

def nextQuery (findAddr : Searcher) : Program (List Bool × Bool) Input :=
  let state : Program (List Bool × Bool) (List Bool) := Program.first
  let info := decodeP.map state
  let arity := out1 info
  let address := tailP.map (findAddr.map (state.zip arity))
  let marker := tag.map (Program.second : Program (List Bool × Bool) Bool)
  let detail := pack (out3 info) address marker
  (pack arity (out2 info) detail).zip (reserve.map arity)

private def nextCode (findAddr findCode : Searcher) : Program (List Bool × Bool) (List Bool) :=
  findCode.map (nextQuery findAddr)

def init : Program (List Bool) (List Bool) :=
  pack Program.identity (Program.constant []) (Program.constant [])

def update (findAddr findCode : Searcher) : Program (List Bool × Bool) (List Bool) :=
  let state : Program (List Bool × Bool) (List Bool) := Program.first
  let info := decodeP.map state
  let candidate := nextCode findAddr findCode
  let saved := pack (out1 info) (increment.map (out2 info)) (tailP.map candidate)
  Program.select (nonempty.map state)
    (Program.select (nonempty.map candidate) saved (Program.constant [])) (Program.constant [])

def extend (findAddr findCode : Searcher)
    (u code : List Bool) (k : ℕ) (b : Bool) : Option (List Bool) :=
  let result := (nextCode findAddr findCode).run (word u k code,b)
  if result.isEmpty then none else some result.tail

private theorem word_nonempty (u c : List Bool) (k : ℕ) : (word u k c).isEmpty = false := by
  have positive : 0 < (word u k c).length := by
    unfold word
    rw [encode_length]
    omega
  cases hw : word u k c with
  | nil => simp [hw] at positive
  | cons _ _ => rfl

private theorem init_word (u : List Bool) : init.run u = word u 0 [] := rfl

private theorem update_dead (findAddr findCode : Searcher) (b : Bool) :
    (update findAddr findCode).run ([],b) = [] := rfl

set_option maxHeartbeats 900000 in
private theorem update_word (findAddr findCode : Searcher) (u code : List Bool) (k : ℕ) (b : Bool) :
    (update findAddr findCode).run (word u k code,b) =
      (extend findAddr findCode u code k b).elim [] (word u (k+1)) := by
  let s := word u k code
  let found := (nextCode findAddr findCode).run (s,b)
  change (if !s.isEmpty then
    if !found.isEmpty then encode ((decode s).1,nextCounter (decode s).2.1,found.tail) else []
    else []) = (if found.isEmpty then none else some found.tail).elim [] (word u (k+1))
  have hs : s.isEmpty = false := word_nonempty u code k
  have parse : decode s = (u,(bitEncode k).reverse,code) := decode_encode _ _ _
  simp only [hs, Bool.not_false, if_true, parse, nextCounter,
    CounterMachine.index_reverse_bitEncode_nat]
  cases found <;> rfl

private theorem result_word (u : List Bool) (k : ℕ) (c : List Bool) :
    nonempty.run (word u k c) = true := by
  change (!(word u k c).isEmpty) = true
  simp only [word_nonempty, Bool.not_false]

private theorem address_tail (findAddr : Searcher) (addressCorrect : Correct addressTest.run findAddr.run)
    (u code : List Bool) (k : ℕ) (range : k < 2^u.length) :
    let a := (findAddr.run (word u k code,u)).tail
    a.length = u.length ∧ index a = k := by
  let data := word u k code
  obtain ⟨a, ha, _⟩ := address_exists_unique u.length k range
  have existsGood : ∃ b : List Bool, b.length ≤ u.length ∧ addressTest.run (data,b) = true :=
    ⟨a,ha.1.le,(addressTest_word u code a k).2 ha⟩
  have some : findAddr.run (data,u) ≠ [] :=
    fun h => ((addressCorrect data u).1.mp h) existsGood
  obtain ⟨b, _, accepted, eq⟩ := (addressCorrect data u).2 some
  rw [eq]
  exact (addressTest_word u code b k).mp accepted

set_option maxHeartbeats 900000 in
private theorem nextCode_word (findAddr findCode : Searcher) (u code : List Bool) (k : ℕ) (b : Bool) :
    (nextCode findAddr findCode).run (word u k code,b) =
      findCode.run (mergeQuery u (bitEncode k).reverse code
        (findAddr.run (word u k code,u)).tail b,budget u) := by
  let s := word u k code
  change findCode.run (encode ((decode s).1,(decode s).2.1,encode ((decode s).2.2,
      (findAddr.run (s,(decode s).1)).tail,if b then [true] else [])),budget (decode s).1) = _
  have parse : decode s = (u,(bitEncode k).reverse,code) := decode_encode _ _ _
  rw [parse]
  rfl

private theorem budget_length (u : List Bool) : (budget u).length = (u.length+1)^4 := by
  simp [budget]

private theorem extend_word (eval : Program Input Bool)
    (findAddr findBad findCode : Searcher)
    (hAddr : Correct addressTest.run findAddr.run)
    (hBad : Correct (badTest eval).run findBad.run)
    (hCode : Correct (mergeTest eval findBad).run findCode.run)
    (u c : List Bool) (k : ℕ) (bit : Bool) (range : k < 2^u.length) :
    let valid := fun d => small u d ∧
      (∀ i < k, readAt eval.run u.length d i = readAt eval.run u.length c i) ∧
      readAt eval.run u.length d k = bit
    (∀ d, extend findAddr findCode u c k bit = some d → valid d) ∧
      ((∃ d, valid d) → (extend findAddr findCode u c k bit).isSome) := by
  let a := (findAddr.run (word u k c,u)).tail
  obtain ⟨len, index_a⟩ := address_tail findAddr hAddr u c k range
  let q := mergeQuery u (bitEncode k).reverse c a bit
  let found := findCode.run (q,budget u)
  have test (d : List Bool) :
      (mergeTest eval findBad).run (q,d) = true ↔
        (∀ i < k, readAt eval.run u.length d i = readAt eval.run u.length c i) ∧
        readAt eval.run u.length d k = bit := by
    let bad := badQuery u (bitEncode k).reverse c d
    have failed : findBad.run (bad,u) = [] ↔ ¬ ∃ addr : List Bool, addr.length ≤ u.length ∧
        disagreement eval.run u.length k c d addr = true := by
      simpa only [bad,badTest_query] using (hBad bad u).1
    exact (mergeTest_query eval findBad u c a d k bit).trans
      (replacement_spec eval.run u c d a _ k bit _ _ range len index_a
        (readAt_address eval.run u.length c) (readAt_address eval.run u.length d) failed)
  have eq : extend findAddr findCode u c k bit =
      if found.isEmpty then none else some found.tail := by
    unfold extend
    rw [nextCode_word]
  dsimp only
  constructor
  · intro d hd
    have nonzero : found ≠ [] := by
      intro empty
      rw [eq, empty] at hd
      simp at hd
    obtain ⟨w, size, accept, output⟩ := (hCode q (budget u)).2 nonzero
    have exactOut : found = true :: w := output
    rw [eq, exactOut] at hd
    have equal : w = d := Option.some.inj hd
    subst d
    rw [budget_length] at size
    exact ⟨size,(test w).mp accept⟩
  · rintro ⟨d, hd, good⟩
    have existsGood : ∃ w : List Bool, w.length ≤ (budget u).length ∧
        (mergeTest eval findBad).run (q,w) = true :=
      ⟨d,by simpa only [budget_length, small] using hd,(test d).2 good⟩
    have nonzero : found ≠ [] := fun zero => ((hCode q (budget u)).1.mp zero) existsGood
    obtain ⟨w, _, _, output⟩ := (hCode q (budget u)).2 nonzero
    rw [eq]
    have exactOut : found = true :: w := output
    rw [exactOut]
    rfl

/-- The exact streaming recognizer specification in the second child. -/
theorem h2
    (search : ∀ test : Input → Bool, IsPolyTime test →
      ∃ f : Input → List Bool, IsPolyTime f ∧ Correct test f)
    (eval : Input → Bool) (evalTime : IsPolyTime eval) :
    ∃ (startProc : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime startProc ∧ IsPolyTime step ∧ IsPolyTime out ∧
      (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
        (initialBits.foldl (fun s b => step (s,b)) (startProc (List.replicate n false))).length ≤
          (n+1)^k+k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s,b)) (startProc (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n+1)^4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code,addr) = (table[index addr]?).getD false) := by
  let ev : Program Input Bool := ⟨eval,evalTime⟩
  obtain ⟨findA, tA, cA⟩ := search addressTest.run addressTest.time
  let a : Searcher := ⟨findA,tA⟩
  obtain ⟨findB, tB, cB⟩ := search (badTest ev).run (badTest ev).time
  let b : Searcher := ⟨findB,tB⟩
  obtain ⟨findC, tC, cC⟩ := search (mergeTest ev b).run (mergeTest ev b).time
  let c : Searcher := ⟨findC,tC⟩
  let step := update a c
  have correct := certify_stream eval init.run step.run nonempty.run (extend a c)
    init_word (update_dead a c) (update_word a c) rfl result_word (extend_word ev a b c cA cB cC)
  refine ⟨init.run,step.run,nonempty.run,12,init.time,step.time,nonempty.time,?_,?_⟩
  · intro n bits h
    have h' : bits.length ≤ 2^(List.replicate n false).length := by simpa using h
    simpa only [List.length_replicate] using (correct (List.replicate n false) bits h').1
  · intro n table h
    have full : table.length = 2^(List.replicate n false).length := by simpa using h
    simpa only [small,List.length_replicate] using
      (correct (List.replicate n false) table full.le).2 full


end StreamingMachine


theorem IntegratedResearch.r2_h2 : OMA.R_ComplexityTheory_P_ne_NP_R2.H2 := by
  exact StreamingMachine.h2

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

theorem r2_h3_implies_separation
    (h3 : OMA.R_ComplexityTheory_P_ne_NP_R2.H3) :
    P ≠ NP :=
  OMA.R_ComplexityTheory_P_ne_NP_R2.main r2_h1 r2_h2 h3

theorem r2_h3_excluded_by_collapse (h : P = NP) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 :=
  fun h3 => r2_h3_implies_separation h3 h

theorem r2_h3_excluded_by_uniform_certificate
    (h : ProjectedUniformCertificate) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 :=
  r2_h3_excluded_by_collapse (PNP_FROM_PROJECTED_CERTIFICATE h)

theorem all_three_routes
    (h : OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∨
      OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∨
      OMA.R_ComplexityTheory_P_ne_NP_R4.H1) : P ≠ NP := by
  rcases h with h1 | h2 | h4
  · exact OMA.R_ComplexityTheory_P_ne_NP_R1.main r1_h1 h1
  · exact r2_h3_implies_separation h2
  · exact OMA.R_ComplexityTheory_P_ne_NP_R4.main h4 r4_h2

theorem all_remaining_steps_excluded (h : ProjectedUniformCertificate) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1 :=
  ⟨r1_excluded_by_certificate h,
   r2_h3_excluded_by_uniform_certificate h,
   r4_excluded_by_certificate h⟩

end IntegratedResearch



namespace IntegratedResearch
open ComplexityTheory StructuralPNP Turing

/-- Positive decision condition, strengthened to all polynomial witness bounds. -/
def PositiveA : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ D : List Bool → Bool, IsPolyTime D ∧
      ∀ x, D x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true

/-- Exact positive conclusion of official R2.H2. -/
def PositiveB : Prop :=
  ∀ eval : (List Bool × List Bool) → Bool, IsPolyTime eval →
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

/-- Exact positive conclusion of official R4.H2. -/
def PositiveC : Prop :=
  ∀ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) →
      ∃ invert : ℕ × List Bool × List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
          id invert) ∧ ∀ (n : ℕ) (x : Fin n → Bool),
            f (invert (n, f (List.ofFn x), [])) = f (List.ofFn x)

theorem positive_a_iff : PositiveA ↔ P = NP :=
  final_integrated_complexity_iff.symm

theorem np_decision_from_a (ha : PositiveA) :
    ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L := by
  intro L hL
  change L ∈ P
  rw [positive_a_iff.mp ha]
  exact hL

theorem positive_b_from_a (ha : PositiveA) : PositiveB :=
  r2_h2 (r2_h1 (np_decision_from_a ha))

theorem positive_c_from_a (ha : PositiveA) : PositiveC :=
  r4_h2 (np_decision_from_a ha)

theorem positive_a_excludes_r1 (ha : PositiveA) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro h
  exact (OMA.R_ComplexityTheory_P_ne_NP_R1.main r1_h1 h)
    (positive_a_iff.mp ha)

theorem positive_b_excludes_r2 (hb : PositiveB) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  rintro ⟨eval, ht, hn⟩
  exact hn (hb eval ht)

theorem positive_conditions_iff_collapse :
    (PositiveA ∧ PositiveB ∧ PositiveC) ↔ P = NP := by
  constructor
  · intro h
    exact positive_a_iff.mp h.1
  · intro h
    have ha := positive_a_iff.mpr h
    exact ⟨ha, positive_b_from_a ha, positive_c_from_a ha⟩

theorem positive_conditions_iff_certificate :
    (PositiveA ∧ PositiveB ∧ PositiveC) ↔ ProjectedUniformCertificate :=
  positive_conditions_iff_collapse.trans FINAL_PNP_IFF_PROJECTED_CERTIFICATE

theorem positive_from_certificate (h : ProjectedUniformCertificate) :
    PositiveA ∧ PositiveB ∧ PositiveC :=
  positive_conditions_iff_certificate.mpr h

end IntegratedResearch

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

theorem FINAL_FROM_13 :
    ProjectedUniformCertificate ↔
    (P = NP ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1) := by
  constructor
  · intro h
    exact ⟨PNP_FROM_PROJECTED_CERTIFICATE h,
           all_remaining_steps_excluded h⟩
  · intro h
    exact FINAL_PNP_IFF_PROJECTED_CERTIFICATE.mp h.1

theorem final_positive_and_routes :
    (PositiveA ∧ PositiveB ∧ PositiveC) ↔
    (P = NP ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1) :=
  positive_conditions_iff_certificate.trans FINAL_FROM_13

end IntegratedResearch



namespace IntegratedResearch
open ComplexityTheory StructuralPNP Turing

/-- Exact positive counterpart of the first remaining official step. -/
def FixedLengthDecision : Prop :=
  ∀ (d : Nat) (R : (List Bool × List Bool) → Bool) (L : List Bool → Bool),
    IsPolyTime R →
    (∀ x w : List Bool, R (x,w) = true → w.length = x.length ^ d + d) →
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x,w) = true) →
    IsPolyTime L

theorem fixed_length_positive_iff :
    FixedLengthDecision ↔ ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  classical
  constructor
  · intro h
    rintro ⟨d,R,L,hR,hlen,hL,hn⟩
    exact hn (h d R L hR hlen hL)
  · intro h d R L hR hlen hL
    by_contra hn
    exact h ⟨d,R,L,hR,hlen,hL,hn⟩

theorem streaming_positive_iff :
    PositiveB ↔ ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  classical
  constructor
  · exact positive_b_excludes_r2
  · intro h eval ht
    by_contra hn
    exact h ⟨eval,ht,hn⟩

/-- The inversion conclusion alone refutes the exact one-way existence claim. -/
theorem inversion_positive_excludes_one_way (hc : PositiveC) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro ⟨f, hf, security⟩
  obtain ⟨invert, hi, correct⟩ := hc f hf
  obtain ⟨N, _, negligible⟩ := security invert 0 hi 0
  have bad := negligible N le_rfl
  have allSamples (z : (Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool)) :
      f (invert (N, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) := by
    have empty : List.ofFn z.2 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [empty]
    exact correct N z.1
  rw [Finset.filter_true_of_mem (fun z _ => allSamples z)] at bad
  simp at bad

/-- Seven positions, preserving the four proven original steps and replacing
the other three by positive decision, streaming and inversion conditions.
The latter are not asserted unconditionally. -/
def SevenPositiveSteps : Prop :=
  OMA.R_ComplexityTheory_P_ne_NP_R1.H1 ∧
  FixedLengthDecision ∧
  OMA.R_ComplexityTheory_P_ne_NP_R2.H1 ∧
  OMA.R_ComplexityTheory_P_ne_NP_R2.H2 ∧
  PositiveB ∧ PositiveC ∧
  OMA.R_ComplexityTheory_P_ne_NP_R4.H2

theorem seven_steps_from_a (ha : PositiveA) : SevenPositiveSteps :=
  ⟨r1_h1, fixed_length_positive_iff.mpr (positive_a_excludes_r1 ha),
   r2_h1, r2_h2, positive_b_from_a ha, positive_c_from_a ha, r4_h2⟩

theorem seven_steps_exclude_routes (h : SevenPositiveSteps) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  obtain ⟨_,a,_,_,b,c,_⟩ := h
  exact ⟨fixed_length_positive_iff.mp a, streaming_positive_iff.mp b,
    inversion_positive_excludes_one_way c⟩

end IntegratedResearch

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

/-- Remove exactly the four established catalogue propositions. -/
theorem seven_steps_reduced :
    SevenPositiveSteps ↔ (FixedLengthDecision ∧ PositiveB ∧ PositiveC) := by
  constructor
  · rintro ⟨_,a,_,_,b,c,_⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨r1_h1,a,r2_h1,r2_h2,b,c,r4_h2⟩

/-- Exact propositional complement of the remaining separation routes. -/
theorem blocked_routes_iff :
    (¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
     ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
     ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1) ↔
    ¬ (OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∨
       OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∨
       OMA.R_ComplexityTheory_P_ne_NP_R4.H1) := by
  constructor
  · rintro ⟨h1,h2,h4⟩ (a | b | c)
    · exact h1 a
    · exact h2 b
    · exact h4 c
  · intro h
    exact ⟨fun a => h (Or.inl a), fun b => h (Or.inr (Or.inl b)),
      fun c => h (Or.inr (Or.inr c))⟩

/-- Existing proofs reduce the full positive programme to one uniform decision
obligation, not an unconditional witness for that obligation. -/
theorem final_single_obligation :
    (PositiveA ∧ SevenPositiveSteps) ↔ NP ⊆ P := by
  constructor
  · intro h
    exact np_subset_p (final_collapse_iff.mp (positive_a_iff.mp h.1))
  · intro h
    have ha : PositiveA := positive_a_iff.mpr
      (final_collapse_iff.mpr (universal_iff.mpr h))
    exact ⟨ha,seven_steps_from_a ha⟩

end IntegratedResearch



/- Upstream lefttosolve2/open-math-agents/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.lean; blob 1a8f101d42afd0acff5ed729d2996e222ade2626. Original notices preserved. -/

-- Credit: @NotoriousPyro

/-! Fixed-length verification and deterministic hardness for explicit 3-SAT.
The input consists of clauses of exactly three signed literals.
A literal is its polarity followed by its unary variable index and a terminator.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  IsPolyTime R

def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  ¬ IsPolyTime L

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro hverify hhard
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  refine ⟨1, R, L, hverify, ?_, ?_, hhard⟩
  · intro x w h
    have hle : w.length = x.length+1 := by
      change (decide (w.length = x.length+1) && _) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simpa only [pow_one] using hle
  · intro x
    simp only [L, decide_eq_true_eq, pow_one]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2



/- Upstream lefttosolve2/open-math-agents/reductions/ComplexityTheory.P_ne_NP.R4.H1.R1.lean; blob 0690ead9dee7d65a1ed2aae58abce10517fdeac3. Original notices preserved. -/

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1

/-!
# Yao's Averaging Principle for Uniform One-Way Function Inverters

Reduces `ComplexityTheory.P_ne_NP.R4.H1` (existence of a polynomial-time one-way function secure
against uniform probabilistic inverters using `coins.eval n` random bits) to deterministic
polynomial-advice security by fixing the random coin tape `r : Fin (coins.eval n) → Bool`:

* `H1`: averaging over fixed random tapes `r : Fin m → Bool` transfers a strict uniform upper bound
  `< q` on every deterministic inversion probability over `Fin n → Bool` to the joint randomized
  inversion probability over `(Fin n → Bool) × (Fin m → Bool)` with denominator `2 ^ (n + m)`.
* `H2`: existence of a polynomial-time one-way function whose deterministic inversion probability
  over `Fin n → Bool` is strictly below `1 / n ^ k` for every fixed polynomial-length advice tape
  `r : Fin (coins.eval n) → Bool` and all sufficiently large `n`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1

/-- Averaging principle for randomized inversion: if every fixed coin string `r` has deterministic
inversion probability strictly below `q`, then the randomized inversion probability is strictly
below `q`. -/
def H1 : Prop :=
  ∀ (f : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool)
    (n m : ℕ) (q : ℚ),
    (∀ r : Fin m → Bool,
      (((Finset.univ.filter fun x : Fin n → Bool =>
        let y := f (List.ofFn x)
        f (invert (n, y, List.ofFn r)) = y).card : ℚ) / (2 : ℚ) ^ n) < q) →
    (((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
      let y := f (List.ofFn sample.1)
      f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + m)) < q

/-- Existence of a polynomial-time one-way function secure against deterministic polynomial-advice
inverters for every fixed coin string of length `coins.eval n`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime enc id invert) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (coins.eval n) → Bool,
        (((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) / (2 : ℚ) ^ n) < 1 / (n : ℚ) ^ k

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro havg ⟨f, hf, hsec⟩
  refine ⟨f, hf, fun invert coins hi k => ?_⟩
  obtain ⟨N, hN, hbound⟩ := hsec invert coins hi k
  exact ⟨N, hN, fun n hn => havg f invert n (coins.eval n) (1 / (n : ℚ) ^ k) (hbound n hn)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1


/- Upstream lefttosolve2/open-math-agents/reductions/ComplexityTheory.P_ne_NP.R4.H1.R2.lean; blob b030786bdb7cbb887c53ee25b9e5e3f271624737. Original notices preserved. -/

-- Credit: @NotoriousPyro

/-!
The first hypothesis asks for inverse-polynomial failure against every uniform
probabilistic inverter. The second is the weak-to-strong amplification theorem
with the same machine input and the same any-preimage success test.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2

open ComplexityTheory Turing

def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (c : ℕ),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ)^c ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n,y,List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ)^(n + coins.eval n)

def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (c : ℕ),
    Nonempty (TM2ComputableInPolyTime id id f) →
    (∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ)^c ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n,y,List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ)^(n + coins.eval n)) →
    ∃ g : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
        Nonempty (TM2ComputableInPolyTime enc id invert) →
        ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := g (List.ofFn z.1)
            g (invert (n,y,List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ)^(n + coins.eval n) < 1 / (n : ℚ)^k

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro ⟨f,c,timed,weak⟩ amplify
  exact amplify f c timed weak

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2


/- Upstream lefttosolve2/open-math-agents/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H1.lean; blob 5e222cc0ac8dd9105f668e8af97ac5a6e9768816. Original notices preserved. -/

/-!
# Linear-time `FinTM2` verifier for explicit signed-unary 3-SAT

Proves `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H1` by constructing a 5-stack `FinTM2`
deciding the explicit signed-unary 3-SAT relation `R` in at most `N + 14` steps where
`N = (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1`.
-/

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2
-- Credit: @Zauberio

namespace SatVerifierTM2

open ComplexityTheory Turing StateTransition BitstringEncoding
open Turing.TM2.Stmt

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit

private def satUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def satLit : List Bool → Option (Lit × List Bool)
  | [] => none
  | p :: rest => (satUnary rest).map (fun a => ((p, a.1), a.2))

private def satClause : List Bool → Option (Clause × List Bool) := fun bits => do
  let (a, rest) ← satLit bits
  let (b, rest) ← satLit rest
  let (c, rest) ← satLit rest
  some ((a, b, c), rest)

private def satFormula : ℕ → List Bool → Option (List Clause) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ previous bits => if bits.isEmpty then some [] else do
      let (c, rest) ← satClause bits
      let cs ← previous rest
      some (c :: cs))

private def satValue (w : List Bool) (l : Lit) : Bool :=
  w[l.2]?.getD false == l.1

private def clauseOk (w : List Bool) (n : ℕ) (c : Clause) : Bool :=
  decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n) &&
    (satValue w c.1 || satValue w c.2.1 || satValue w c.2.2)

private def satR (p : List Bool × List Bool) : Bool :=
  decide (p.2.length = p.1.length + 1) &&
    match satFormula p.1.length p.1 with
    | none => false
    | some cs =>
      cs.all (fun c => decide (c.1.2 < p.1.length + 1) &&
        decide (c.2.1.2 < p.1.length + 1) && decide (c.2.2.2 < p.1.length + 1)) &&
        cs.all (fun c => satValue p.2 c.1 || satValue p.2 c.2.1 || satValue p.2 c.2.2)

private def evalFormula (w : List Bool) (fuel : ℕ) (bits : List Bool) : Bool :=
  match satFormula fuel bits with
  | none => false
  | some cs => cs.all (clauseOk w w.length)

/- ## Pure properties of the parser and evaluator -/

private lemma satUnary_length_lt {bits rest : List Bool} {v : ℕ}
    (h : satUnary bits = some (v, rest)) : rest.length + v + 1 = bits.length := by
  induction bits generalizing v rest with
  | nil => simp [satUnary] at h
  | cons b t ih =>
    cases b with
    | false =>
      simp [satUnary] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    | true =>
      simp only [satUnary, cond_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', rest'⟩, h', hpair⟩
      injection hpair with hv hr
      subst hv hr
      have := ih h'
      simp
      omega

private lemma satLit_length_lt {bits rest : List Bool} {l : Lit}
    (h : satLit bits = some (l, rest)) : rest.length + l.2 + 2 = bits.length := by
  cases bits with
  | nil => simp [satLit] at h
  | cons p t =>
    simp only [satLit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨v, rest'⟩, hv, hpair⟩
    injection hpair with hl hr
    subst hl hr
    have := satUnary_length_lt hv
    simp
    omega

private lemma satUnary_true (t : List Bool) :
    satUnary (true :: t) = (satUnary t).map (fun p => (p.1 + 1, p.2)) := rfl

private lemma satClause_length_lt {bits rest : List Bool} {c : Clause}
    (h : satClause bits = some (c, rest)) : rest.length + 6 ≤ bits.length := by
  simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  rcases h with ⟨⟨a, r1⟩, ha, ⟨b, r2⟩, hb, ⟨d, r3⟩, hd, hpair⟩
  dsimp only at hb hd hpair
  injection hpair with hc hr
  subst hc hr
  have h1 := satLit_length_lt ha
  have h2 := satLit_length_lt hb
  have h3 := satLit_length_lt hd
  omega

private lemma satFormula_succ_cons (k : ℕ) (b : Bool) (t : List Bool) :
    satFormula (k + 1) (b :: t) =
      (satClause (b :: t)).bind (fun cr => (satFormula k cr.2).map (cr.1 :: ·)) := by
  change (if (b :: t).isEmpty then some [] else
    (satClause (b :: t)).bind fun cr => (satFormula k cr.2).bind fun cs => some (cr.1 :: cs)) = _
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  cases satClause (b :: t) with
  | none => rfl
  | some cr =>
    simp only [Option.bind_some]
    cases satFormula k cr.2 <;> rfl

private lemma satFormula_fuel_eq {f1 f2 : ℕ} {bits : List Bool}
    (hf1 : bits.length ≤ f1) (hf2 : bits.length ≤ f2) :
    satFormula f1 bits = satFormula f2 bits := by
  induction f1 generalizing f2 bits with
  | zero =>
    have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf1)
    subst hnil
    cases f2 <;> rfl
  | succ f1 ih =>
    cases bits with
    | nil =>
      cases f2 <;> rfl
    | cons b t =>
      cases f2 with
      | zero => simp at hf2
      | succ f2 =>
        rw [satFormula_succ_cons, satFormula_succ_cons]
        cases hc : satClause (b :: t) with
        | none => rfl
        | some cr =>
          rcases cr with ⟨c, rest⟩
          have hlen := satClause_length_lt hc
          have h1 : rest.length ≤ f1 := by simp only [List.length_cons] at hf1 hlen; omega
          have h2 : rest.length ≤ f2 := by simp only [List.length_cons] at hf2 hlen; omega
          simp only [Option.bind_some, ih h1 h2]

private lemma list_all_and {α : Type} (l : List α) (p q : α → Bool) :
    (l.all p && l.all q) = l.all (fun a => p a && q a) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, ← ih]
    cases p a <;> cases q a <;> cases t.all p <;> cases t.all q <;> rfl

private lemma satR_eq_evalFormula (x w : List Bool) (hw : w.length = x.length + 1) :
    satR (x, w) = evalFormula w x.length x := by
  simp only [satR, evalFormula, hw, decide_true, Bool.true_and]
  cases satFormula x.length x with
  | none => rfl
  | some cs =>
    dsimp only
    rw [list_all_and]
    rfl

/- ## Bitstring encoding lemmas -/

private lemma bitEncode_list_nil :
    BitstringEncoding.bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.bitEncode (b :: l) = true :: b :: false :: BitstringEncoding.bitEncode l := rfl

private lemma delimit_bitEncode_nil :
    delimit (BitstringEncoding.bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (BitstringEncoding.bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (BitstringEncoding.bitEncode l) := rfl

private lemma bitEncode_list_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp [ih]
    omega

private lemma bitEncode_pair_length (p : List Bool × List Bool) :
    (BitstringEncoding.bitEncode p).length = 6 * p.1.length + 3 * p.2.length + 1 := by
  change (delimit (BitstringEncoding.bitEncode p.1) ++ BitstringEncoding.bitEncode p.2).length = _
  rw [List.length_append, length_delimit, bitEncode_list_length, bitEncode_list_length]
  omega

/- ## The 5-stack linear-time FinTM2 -/

private inductive Label where
  | decodeX
  | decodeW
  | checkLenInit
  | checkLenLoop
  | clauseStart
  | litStart
  | readUnary
  | rewindW
  | clearIO
  | clearXRev
  | clearX
  | clearWRev
  | clearW
  | finish
deriving DecidableEq

private def labelToFin : Label → Fin 14
  | .decodeX => 0
  | .decodeW => 1
  | .checkLenInit => 2
  | .checkLenLoop => 3
  | .clauseStart => 4
  | .litStart => 5
  | .readUnary => 6
  | .rewindW => 7
  | .clearIO => 8
  | .clearXRev => 9
  | .clearX => 10
  | .clearWRev => 11
  | .clearW => 12
  | .finish => 13

private def finToLabel : Fin 14 → Label
  | ⟨0, _⟩ => .decodeX
  | ⟨1, _⟩ => .decodeW
  | ⟨2, _⟩ => .checkLenInit
  | ⟨3, _⟩ => .checkLenLoop
  | ⟨4, _⟩ => .clauseStart
  | ⟨5, _⟩ => .litStart
  | ⟨6, _⟩ => .readUnary
  | ⟨7, _⟩ => .rewindW
  | ⟨8, _⟩ => .clearIO
  | ⟨9, _⟩ => .clearXRev
  | ⟨10, _⟩ => .clearX
  | ⟨11, _⟩ => .clearWRev
  | ⟨12, _⟩ => .clearW
  | ⟨13, _⟩ => .finish

private def labelEquiv : Label ≃ Fin 14 where
  toFun := labelToFin
  invFun := finToLabel
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance : Fintype Label :=
  Fintype.ofEquiv (Fin 14) labelEquiv.symm

private structure State where
  res : Bool
  clauseSat : Bool
  litIdx : Fin 3
  pol : Bool
  b1 : Option Bool
  b2 : Option Bool
deriving DecidableEq

private def stateEquiv :
    State ≃ Bool × Bool × Fin 3 × Bool × Option Bool × Option Bool where
  toFun s := (s.res, s.clauseSat, s.litIdx, s.pol, s.b1, s.b2)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

private instance : Fintype State :=
  Fintype.ofEquiv _ stateEquiv.symm

private def initState : State :=
  ⟨false, false, 0, false, none, none⟩

private abbrev SatStmt := TM2.Stmt (fun _ : Fin 5 => Bool) Label State

private def rejectStmt : SatStmt :=
  load (fun s => { s with res := false }) <| goto (fun _ => .clearIO)

private def clearStmt (k : Fin 5) (cur nxt : Label) : SatStmt :=
  pop k (fun s o => { s with b1 := o }) <|
    branch (fun s => s.b1.isSome)
      (goto (fun _ => cur))
      (goto (fun _ => nxt))

private def satProg : Label → SatStmt
  | .decodeX =>
    pop 0 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1 == some true)
        (pop 0 (fun s _ => s) <|
         pop 0 (fun s _ => s) <|
         pop 0 (fun s o => { s with b1 := o }) <|
         pop 0 (fun s _ => s) <|
         pop 0 (fun s _ => s) <|
         push 1 (fun s => s.b1.getD false) <|
         goto (fun _ => .decodeX))
        (goto (fun _ => .decodeW))
  | .decodeW =>
    pop 0 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (pop 0 (fun s o => { s with b1 := o }) <|
         pop 0 (fun s _ => s) <|
         push 3 (fun s => s.b1.getD false) <|
         goto (fun _ => .decodeW))
        (goto (fun _ => .checkLenInit))
  | .checkLenInit =>
    pop 3 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (push 4 (fun s => s.b1.getD false) <| goto (fun _ => .checkLenLoop))
        rejectStmt
  | .checkLenLoop =>
    pop 1 (fun s o => { s with b1 := o }) <|
      pop 3 (fun s o => { s with b2 := o }) <|
        branch (fun s => s.b1.isSome)
          (branch (fun s => s.b2.isSome)
            (push 2 (fun s => s.b1.getD false) <|
             push 4 (fun s => s.b2.getD false) <|
             goto (fun _ => .checkLenLoop))
            rejectStmt)
          (branch (fun s => s.b2.isSome)
            rejectStmt
            (goto (fun _ => .clauseStart)))
  | .clauseStart =>
    pop 2 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (load (fun s => { s with pol := s.b1.getD false, litIdx := 0, clauseSat := false }) <|
         goto (fun _ => .readUnary))
        (load (fun s => { s with res := true }) <| goto (fun _ => .clearIO))
  | .litStart =>
    pop 2 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (load (fun s => { s with pol := s.b1.getD false }) <|
         goto (fun _ => .readUnary))
        rejectStmt
  | .readUnary =>
    pop 2 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (branch (fun s => s.b1.getD false)
          (pop 4 (fun s o => { s with b2 := o }) <|
           branch (fun s => s.b2.isSome)
             (push 3 (fun s => s.b2.getD false) <| goto (fun _ => .readUnary))
             rejectStmt)
          (peek 4 (fun s o => { s with b2 := o }) <|
           branch (fun s => s.b2.isSome)
             (load (fun s => { s with clauseSat := s.clauseSat || (s.b2.getD false == s.pol) }) <|
              goto (fun _ => .rewindW))
             rejectStmt))
        rejectStmt
  | .rewindW =>
    pop 3 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (push 4 (fun s => s.b1.getD false) <| goto (fun _ => .rewindW))
        (branch (fun s => s.litIdx == 0)
          (load (fun s => { s with litIdx := 1 }) <| goto (fun _ => .litStart))
          (branch (fun s => s.litIdx == 1)
            (load (fun s => { s with litIdx := 2 }) <| goto (fun _ => .litStart))
            (branch (fun s => s.clauseSat)
              (goto (fun _ => .clauseStart))
              rejectStmt)))
  | .clearIO => clearStmt 0 .clearIO .clearXRev
  | .clearXRev => clearStmt 1 .clearXRev .clearX
  | .clearX => clearStmt 2 .clearX .clearWRev
  | .clearWRev => clearStmt 3 .clearWRev .clearW
  | .clearW => clearStmt 4 .clearW .finish
  | .finish =>
    push 0 (fun s => s.res) <|
      load (fun _ => initState) <|
        halt

private def satTM : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Label
  main := .decodeX
  σ := State
  initialState := initState
  m := satProg

/- ## Stack helper, configuration helper, and EvalsToInTime combinators -/

private def mkStk (io xrev x wrev w : List Bool) : Fin 5 → List Bool
  | ⟨0, _⟩ => io
  | ⟨1, _⟩ => xrev
  | ⟨2, _⟩ => x
  | ⟨3, _⟩ => wrev
  | ⟨4, _⟩ => w

@[local simp] private lemma mkStk_0 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 0 = io := rfl
@[local simp] private lemma mkStk_1 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 1 = xrev := rfl
@[local simp] private lemma mkStk_2 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 2 = x := rfl
@[local simp] private lemma mkStk_3 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 3 = wrev := rfl
@[local simp] private lemma mkStk_4 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 4 = w := rfl

@[local simp] private lemma update_mkStk_0 (io io' xrev x wrev w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 0 io' = mkStk io' xrev x wrev w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_1 (io xrev xrev' x wrev w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 1 xrev' = mkStk io xrev' x wrev w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_2 (io xrev x x' wrev w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 2 x' = mkStk io xrev x' wrev w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_3 (io xrev x wrev wrev' w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 3 wrev' = mkStk io xrev x wrev' w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_4 (io xrev x wrev w w' : List Bool) :
    Function.update (mkStk io xrev x wrev w) 4 w' = mkStk io xrev x wrev w' := by
  funext k; fin_cases k <;> rfl

private abbrev SatCfg := TM2.Cfg (fun _ : Fin 5 => Bool) Label State

private def satStep : SatCfg → Option SatCfg :=
  TM2.step satProg

private lemma satTM_step_eq : satTM.step = satStep := rfl

private lemma initList_satTM (l : List Bool) :
    (initList satTM l : SatCfg) = ⟨some .decodeX, initState, mkStk l [] [] [] []⟩ := by
  unfold initList satTM
  congr 1
  funext k; fin_cases k <;> rfl

private lemma haltList_satTM (l : List Bool) :
    (haltList satTM l : SatCfg) = ⟨none, initState, mkStk l [] [] [] []⟩ := by
  unfold haltList satTM
  congr 1
  funext k; fin_cases k <;> rfl

private lemma satStep_eq (l : Label) (s : State) (io xrev x wrev w : List Bool) :
    satStep ⟨some l, s, mkStk io xrev x wrev w⟩ =
      some (TM2.stepAux (satProg l) s (mkStk io xrev x wrev w)) := rfl

private def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hle : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evalsStep {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

private def evalsStepTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) := by
  refine ⟨⟨hrest.steps + 1, ?_⟩, Nat.add_le_add_right hrest.steps_le_m 1⟩
  rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from hstep]
  exact hrest.evals_in_steps

private def evalsAppend {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private def evalsChain {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ m : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂)
    (hle : m₁ + m₂ ≤ m) : EvalsToInTime f a c m :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

/- ## Phase 5: Cleanup and halt -/

private def evals_finish (s : State) :
    EvalsToInTime satStep ⟨some .finish, s, mkStk [] [] [] [] []⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩) 1 :=
  evalsStep (by simp [satStep_eq, satProg])

private def evals_clearW (s : State) (w : List Bool) :
    EvalsToInTime satStep ⟨some .clearW, s, mkStk [] [] [] [] w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩) (w.length + 2) := by
  induction w generalizing s with
  | nil =>
    exact evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
      (evals_finish { s with b1 := none })
  | cons b t ih =>
    exact evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
      (ih { s with b1 := some b })

private def evals_clearWRev (s : State) (wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearWRev, s, mkStk [] [] [] wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩) (wrev.length + w.length + 3) := by
  induction wrev generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearW { s with b1 := none } w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

private def evals_clearX (s : State) (x wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearX, s, mkStk [] [] x wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩)
      (x.length + wrev.length + w.length + 4) := by
  induction x generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearWRev { s with b1 := none } wrev w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

private def evals_clearXRev (s : State) (xrev x wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearXRev, s, mkStk [] xrev x wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩)
      (xrev.length + x.length + wrev.length + w.length + 5) := by
  induction xrev generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearX { s with b1 := none } x wrev w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

private def evals_cleanup (s : State) (io xrev x wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearIO, s, mkStk io xrev x wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩)
      (io.length + xrev.length + x.length + wrev.length + w.length + 6) := by
  induction io generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearXRev { s with b1 := none } xrev x wrev w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

/- ## Phases 1, 2, 3: Decoding and length check -/

private lemma exists_evals_decodeX (xs tail acc : List Bool) (s : State) :
    ∃ s' : State,
      Nonempty (EvalsToInTime satStep
        ⟨some .decodeX, s, mkStk (delimit (BitstringEncoding.bitEncode xs) ++ tail) acc [] [] []⟩
        (some ⟨some .decodeW, s', mkStk tail (xs.reverse ++ acc) [] [] []⟩)
        (xs.length + 1)) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨{ s with b1 := some false }, ⟨?_⟩⟩
    exact evalsStep (by simp [delimit_bitEncode_nil, satStep_eq, satProg])
  | cons b t ih =>
    rcases ih (b :: acc) { s with b1 := some b } with ⟨s', ⟨hrest⟩⟩
    refine ⟨s', ⟨?_⟩⟩
    have hstep :
        satStep
          ⟨some .decodeX, s,
            mkStk (delimit (BitstringEncoding.bitEncode (b :: t)) ++ tail) acc [] [] []⟩ =
        some ⟨some .decodeX, { s with b1 := some b },
          mkStk (delimit (BitstringEncoding.bitEncode t) ++ tail) (b :: acc) [] [] []⟩ := by
      simp [delimit_bitEncode_cons, satStep_eq, satProg]
    have hrev : (b :: t).reverse ++ acc = t.reverse ++ (b :: acc) := by simp
    rw [hrev]
    exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private lemma exists_evals_decodeW (ws xrev acc : List Bool) (s : State) :
    ∃ s' : State,
      Nonempty (EvalsToInTime satStep
        ⟨some .decodeW, s, mkStk (BitstringEncoding.bitEncode ws) xrev [] acc []⟩
        (some ⟨some .checkLenInit, s', mkStk [] xrev [] (ws.reverse ++ acc) []⟩)
        (ws.length + 1)) := by
  induction ws generalizing acc s with
  | nil =>
    refine ⟨{ s with b1 := none }, ⟨?_⟩⟩
    exact evalsStep (by simp [bitEncode_list_nil, satStep_eq, satProg])
  | cons b t ih =>
    rcases ih (b :: acc) { s with b1 := some b } with ⟨s', ⟨hrest⟩⟩
    refine ⟨s', ⟨?_⟩⟩
    have hstep :
        satStep ⟨some .decodeW, s, mkStk (BitstringEncoding.bitEncode (b :: t)) xrev [] acc []⟩ =
        some ⟨some .decodeW, { s with b1 := some b },
          mkStk (BitstringEncoding.bitEncode t) xrev [] (b :: acc) []⟩ := by
      simp [bitEncode_list_cons, satStep_eq, satProg]
    have hrev : (b :: t).reverse ++ acc = t.reverse ++ (b :: acc) := by simp
    rw [hrev]
    exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private lemma exists_evals_checkLenLoop_eq (xr xacc wr wacc : List Bool) (s : State)
    (hlen : xr.length = wr.length) :
    ∃ s' : State,
      Nonempty (EvalsToInTime satStep
        ⟨some .checkLenLoop, s, mkStk [] xr xacc wr wacc⟩
        (some ⟨some .clauseStart, s', mkStk [] [] (xr.reverse ++ xacc) [] (wr.reverse ++ wacc)⟩)
        (xr.length + 1)) := by
  induction xr generalizing xacc wr wacc s with
  | nil =>
    cases wr with
    | nil =>
      refine ⟨{ s with b1 := none, b2 := none }, ⟨?_⟩⟩
      exact evalsStep (by simp [satStep_eq, satProg])
    | cons _ _ => simp at hlen
  | cons a xt ih =>
    cases wr with
    | nil => simp at hlen
    | cons b wt =>
      have hlen' : xt.length = wt.length := by simpa using hlen
      rcases ih (a :: xacc) wt (b :: wacc) { s with b1 := some a, b2 := some b } hlen' with
        ⟨s', ⟨hrest⟩⟩
      refine ⟨s', ⟨?_⟩⟩
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] (a :: xt) xacc (b :: wt) wacc⟩ =
          some ⟨some .checkLenLoop, { s with b1 := some a, b2 := some b },
            mkStk [] xt (a :: xacc) wt (b :: wacc)⟩ := by
        simp [satStep_eq, satProg]
      have hx : (a :: xt).reverse ++ xacc = xt.reverse ++ (a :: xacc) := by simp
      have hw : (b :: wt).reverse ++ wacc = wt.reverse ++ (b :: wacc) := by simp
      rw [hx, hw]
      exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private def evals_checkLenLoop_ne (xr xacc wr wacc : List Bool) (s : State)
    (hlen : xr.length ≠ wr.length) :
    EvalsToInTime satStep
      ⟨some .checkLenLoop, s, mkStk [] xr xacc wr wacc⟩
      (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
      (2 * xr.length + xacc.length + wr.length + wacc.length + 7) := by
  induction xr generalizing xacc wr wacc s with
  | nil =>
    cases wr with
    | nil => exact absurd rfl hlen
    | cons b wt =>
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] [] xacc (b :: wt) wacc⟩ =
          some ⟨some .clearIO, { s with b1 := none, b2 := some b, res := false },
            mkStk [] [] xacc wt wacc⟩ := by
        simp [satStep_eq, satProg, rejectStmt]
      exact evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := none, b2 := some b, res := false } [] [] xacc wt wacc))
        (by simp; try omega)
  | cons a xt ih =>
    cases wr with
    | nil =>
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] (a :: xt) xacc [] wacc⟩ =
          some ⟨some .clearIO, { s with b1 := some a, b2 := none, res := false },
            mkStk [] xt xacc [] wacc⟩ := by
        simp [satStep_eq, satProg, rejectStmt]
      exact evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := some a, b2 := none, res := false } [] xt xacc [] wacc))
        (by simp; omega)
    | cons b wt =>
      have hlen' : xt.length ≠ wt.length := by intro h; exact hlen (by simp [h])
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] (a :: xt) xacc (b :: wt) wacc⟩ =
          some ⟨some .checkLenLoop, { s with b1 := some a, b2 := some b },
            mkStk [] xt (a :: xacc) wt (b :: wacc)⟩ := by
        simp [satStep_eq, satProg]
      exact evalsMono
        (evalsStepTrans hstep (ih (a :: xacc) wt (b :: wacc) { s with b1 := some a, b2 := some b } hlen'))
        (by simp; omega)

/- ## Phase 4: Rewind, unary literal evaluation, and clause loop -/

private lemma exists_evals_rewindW (xs wrev ws : List Bool) (s : State) :
    ∃ s' : State,
      s'.litIdx = s.litIdx ∧ s'.clauseSat = s.clauseSat ∧
      Nonempty (EvalsToInTime satStep
        ⟨some .rewindW, s, mkStk [] [] xs wrev ws⟩
        (some ⟨some .rewindW, s', mkStk [] [] xs [] (wrev.reverse ++ ws)⟩)
        wrev.length) := by
  induction wrev generalizing ws s with
  | nil =>
    exact ⟨s, rfl, rfl, ⟨EvalsToInTime.refl _ _⟩⟩
  | cons wb wt ih =>
    rcases ih (wb :: ws) { s with b1 := some wb } with ⟨s', hli, hcs, ⟨hrest⟩⟩
    refine ⟨s', hli, hcs, ⟨?_⟩⟩
    have hstep :
        satStep ⟨some .rewindW, s, mkStk [] [] xs (wb :: wt) ws⟩ =
        some ⟨some .rewindW, { s with b1 := some wb }, mkStk [] [] xs wt (wb :: ws)⟩ := by
      simp [satStep_eq, satProg]
    have hrev : (wb :: wt).reverse ++ ws = wt.reverse ++ (wb :: ws) := by simp
    rw [hrev]
    exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private lemma list_getElem?_append_eq {α : Type} (l₁ : List α) (a : α) (l₂ : List α) :
    (l₁ ++ a :: l₂)[l₁.length]? = some a := by
  rw [List.getElem?_append_right (le_refl _)]
  simp

private lemma evals_readUnary_spec (bits wrev ws w : List Bool) (s : State)
    (hw : wrev.reverse ++ ws = w) :
    match satUnary bits with
    | some (v, rem) =>
      if wrev.length + v < w.length then
        ∃ s' : State,
          s'.litIdx = s.litIdx ∧
          s'.clauseSat = (s.clauseSat || (satValue w (s.pol, wrev.length + v))) ∧
          Nonempty (EvalsToInTime satStep
            ⟨some .readUnary, s, mkStk [] [] bits wrev ws⟩
            (some ⟨some .rewindW, s', mkStk [] [] rem [] w⟩)
            (wrev.length + 2 * v + 1))
      else
        Nonempty (EvalsToInTime satStep
          ⟨some .readUnary, s, mkStk [] [] bits wrev ws⟩
          (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
          (2 * bits.length + w.length + 7))
    | none =>
      Nonempty (EvalsToInTime satStep
        ⟨some .readUnary, s, mkStk [] [] bits wrev ws⟩
        (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
        (2 * bits.length + w.length + 7)) := by
  have hwlen : wrev.length + ws.length = w.length := by
    rw [← hw, List.length_append, List.length_reverse]
  induction bits generalizing wrev ws s with
  | nil =>
    simp only [satUnary]
    have hstep :
        satStep ⟨some .readUnary, s, mkStk [] [] [] wrev ws⟩ =
        some ⟨some .clearIO, { s with b1 := none, res := false }, mkStk [] [] [] wrev ws⟩ := by
      simp [satStep_eq, satProg, rejectStmt]
    exact ⟨evalsMono
      (evalsStepTrans hstep
        (evals_cleanup { s with b1 := none, res := false } [] [] [] wrev ws))
      (by simp; omega)⟩
  | cons b t ih =>
    cases b with
    | false =>
      simp only [satUnary, cond_false, Nat.add_zero]
      cases ws with
      | nil =>
        have hnotlt : ¬ wrev.length < w.length := by simp at hwlen; omega
        rw [if_neg hnotlt]
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (false :: t) wrev []⟩ =
            some ⟨some .clearIO, { s with b1 := some false, b2 := none, res := false },
              mkStk [] [] t wrev []⟩ := by
          simp [satStep_eq, satProg, rejectStmt]
        exact ⟨evalsMono
          (evalsStepTrans hstep
            (evals_cleanup { s with b1 := some false, b2 := none, res := false } [] [] t wrev []))
          (by simp; omega)⟩
      | cons wb wt =>
        have hlt : wrev.length < w.length := by simp at hwlen; omega
        rw [if_pos hlt]
        have hget : w[wrev.length]? = some wb := by
          rw [← hw, ← List.length_reverse (as := wrev)]
          exact list_getElem?_append_eq wrev.reverse wb wt
        let s1 : State :=
          { s with b1 := some false, b2 := some wb, clauseSat := s.clauseSat || (wb == s.pol) }
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (false :: t) wrev (wb :: wt)⟩ =
            some ⟨some .rewindW, s1, mkStk [] [] t wrev (wb :: wt)⟩ := by
          simp [satStep_eq, satProg, s1]
        rcases exists_evals_rewindW t wrev (wb :: wt) s1 with ⟨s', hli, hcs, ⟨hrew⟩⟩
        rw [hw] at hrew
        refine ⟨s', hli, ?_, ⟨evalsMono (evalsStepTrans hstep hrew) (by omega)⟩⟩
        rw [hcs]
        simp [s1, satValue, hget]
    | true =>
      cases ws with
      | nil =>
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (true :: t) wrev []⟩ =
            some ⟨some .clearIO, { s with b1 := some true, b2 := none, res := false },
              mkStk [] [] t wrev []⟩ := by
          simp [satStep_eq, satProg, rejectStmt]
        have hrej :
            EvalsToInTime satStep ⟨some .readUnary, s, mkStk [] [] (true :: t) wrev []⟩
              (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
              (2 * (true :: t).length + w.length + 7) :=
          evalsMono
            (evalsStepTrans hstep
              (evals_cleanup { s with b1 := some true, b2 := none, res := false } [] [] t wrev []))
            (by simp; omega)
        rw [satUnary_true]
        cases hrest : satUnary t with
        | none => exact ⟨hrej⟩
        | some vr =>
          rcases vr with ⟨v, rem⟩
          have hnotlt : ¬ wrev.length + (v + 1) < w.length := by simp at hwlen; omega
          simp only [Option.map_some, if_neg hnotlt]
          exact ⟨hrej⟩
      | cons wb wt =>
        have hw' : (wb :: wrev).reverse ++ wt = w := by simpa using hw
        have hwlen' : (wb :: wrev).length + wt.length = w.length := by simp at hwlen ⊢; omega
        let s1 : State := { s with b1 := some true, b2 := some wb }
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (true :: t) wrev (wb :: wt)⟩ =
            some ⟨some .readUnary, s1, mkStk [] [] t (wb :: wrev) wt⟩ := by
          simp [satStep_eq, satProg, s1]
        have hih := ih (wb :: wrev) wt s1 hw' hwlen'
        rw [satUnary_true]
        cases hrest : satUnary t with
        | none =>
          rw [hrest] at hih; dsimp only at hih
          rcases hih with ⟨he⟩
          exact ⟨evalsMono (evalsStepTrans hstep he) (by simp)⟩
        | some vr =>
          rcases vr with ⟨v, rem⟩
          rw [hrest] at hih; dsimp only at hih
          simp only [Option.map_some]
          have hidx : (wb :: wrev).length + v = wrev.length + (v + 1) := by simp; omega
          rw [hidx] at hih
          by_cases hlt : wrev.length + (v + 1) < w.length
          · rw [if_pos hlt] at hih ⊢
            rcases hih with ⟨s', hli, hcs, ⟨he⟩⟩
            refine ⟨s', hli, hcs, ⟨evalsMono (evalsStepTrans hstep he) (by simp; omega)⟩⟩
          · rw [if_neg hlt] at hih ⊢
            rcases hih with ⟨he⟩
            exact ⟨evalsMono (evalsStepTrans hstep he) (by simp)⟩

private lemma evals_oneLit_spec (isFirst : Bool) (bits w : List Bool) (s : State)
    (hnonempty : isFirst = true → bits ≠ []) :
    match satLit bits with
    | some (l, rem) =>
      if l.2 < w.length then
        ∃ s' : State,
          s'.litIdx = (if isFirst then 0 else s.litIdx) ∧
          s'.clauseSat = ((if isFirst then false else s.clauseSat) || satValue w l) ∧
          Nonempty (EvalsToInTime satStep
            ⟨some (if isFirst then .clauseStart else .litStart), s, mkStk [] [] bits [] w⟩
            (some ⟨some .rewindW, s', mkStk [] [] rem [] w⟩)
            (2 * l.2 + 2))
      else
        Nonempty (EvalsToInTime satStep
          ⟨some (if isFirst then .clauseStart else .litStart), s, mkStk [] [] bits [] w⟩
          (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
          (2 * bits.length + w.length + 7))
    | none =>
      Nonempty (EvalsToInTime satStep
        ⟨some (if isFirst then .clauseStart else .litStart), s, mkStk [] [] bits [] w⟩
        (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
        (2 * bits.length + w.length + 7)) := by
  cases bits with
  | nil =>
    cases isFirst with
    | true => exact absurd rfl (hnonempty rfl)
    | false =>
      simp only [satLit, Bool.false_eq_true, ↓reduceIte]
      have hstep :
          satStep ⟨some .litStart, s, mkStk [] [] [] [] w⟩ =
          some ⟨some .clearIO, { s with b1 := none, res := false }, mkStk [] [] [] [] w⟩ := by
        simp [satStep_eq, satProg, rejectStmt]
      exact ⟨evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := none, res := false } [] [] [] [] w))
        (by simp; try omega)⟩
  | cons p t =>
    let s1 : State :=
      if isFirst then { s with b1 := some p, pol := p, litIdx := 0, clauseSat := false }
      else { s with b1 := some p, pol := p }
    have hstep :
        satStep ⟨some (if isFirst then .clauseStart else .litStart), s,
          mkStk [] [] (p :: t) [] w⟩ =
        some ⟨some .readUnary, s1, mkStk [] [] t [] w⟩ := by
      cases isFirst <;> simp [satStep_eq, satProg, s1]
    have hu := evals_readUnary_spec t [] w w s1 (by simp)
    simp only [List.length_nil, Nat.zero_add] at hu
    simp only [satLit]
    cases hrest : satUnary t with
    | none =>
      rw [hrest] at hu; dsimp only at hu
      rcases hu with ⟨he⟩
      exact ⟨evalsMono (evalsStepTrans hstep he) (by simp; try omega)⟩
    | some vr =>
      rcases vr with ⟨v, rem⟩
      rw [hrest] at hu; dsimp only at hu
      simp only [Option.map_some]
      by_cases hlt : v < w.length
      · rw [if_pos hlt] at hu ⊢
        rcases hu with ⟨s', hli, hcs, ⟨he⟩⟩
        refine ⟨s', ?_, ?_, ⟨evalsMono (evalsStepTrans hstep he) (by omega)⟩⟩
        · rw [hli]; cases isFirst <;> simp [s1]
        · rw [hcs]; cases isFirst <;> simp [s1]
      · rw [if_neg hlt] at hu ⊢
        rcases hu with ⟨he⟩
        exact ⟨evalsMono (evalsStepTrans hstep he) (by simp; try omega)⟩

private lemma evals_formula_aux (n : ℕ) :
    ∀ (bits w : List Bool) (s : State),
      bits.length ≤ n →
      Nonempty (EvalsToInTime satStep
        ⟨some .clauseStart, s, mkStk [] [] bits [] w⟩
        (some ⟨none, initState, mkStk [evalFormula w bits.length bits] [] [] [] []⟩)
        (2 * bits.length + w.length + 10)) := by
  induction n with
  | zero =>
    intro bits w s hle
    have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    subst hnil
    have hstep :
        satStep ⟨some .clauseStart, s, mkStk [] [] [] [] w⟩ =
        some ⟨some .clearIO, { s with b1 := none, res := true }, mkStk [] [] [] [] w⟩ := by
      simp [satStep_eq, satProg]
    have hev : evalFormula w ([] : List Bool).length [] = true := rfl
    rw [hev]
    exact ⟨evalsMono
      (evalsStepTrans hstep
        (evals_cleanup { s with b1 := none, res := true } [] [] [] [] w))
      (by simp)⟩
  | succ n ih =>
    intro bits w s hle
    cases bits with
    | nil =>
      have hstep :
          satStep ⟨some .clauseStart, s, mkStk [] [] [] [] w⟩ =
          some ⟨some .clearIO, { s with b1 := none, res := true }, mkStk [] [] [] [] w⟩ := by
        simp [satStep_eq, satProg]
      have hev : evalFormula w ([] : List Bool).length [] = true := rfl
      rw [hev]
      exact ⟨evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := none, res := true } [] [] [] [] w))
        (by simp)⟩
    | cons b0 rest0 =>
      set bits := b0 :: rest0
      have hne : bits ≠ [] := List.cons_ne_nil _ _
      -- Literal 0
      have hlit0 := evals_oneLit_spec true bits w s (fun _ => hne)
      simp only [↓reduceIte, Bool.false_or] at hlit0
      cases hl0 : satLit bits with
      | none =>
        rw [hl0] at hlit0; dsimp only at hlit0
        have hev : evalFormula w bits.length bits = false := by
          simp [evalFormula, bits, satFormula, satClause, hl0]
        rw [hev]
        rcases hlit0 with ⟨he⟩
        exact ⟨evalsMono he (by omega)⟩
      | some ar1 =>
        rcases ar1 with ⟨l0, r1⟩
        rw [hl0] at hlit0; dsimp only at hlit0
        have hlen0 := satLit_length_lt hl0
        by_cases hlt0 : l0.2 < w.length
        · rw [if_pos hlt0] at hlit0
          rcases hlit0 with ⟨s1, hli1, hcs1, ⟨he0⟩⟩
          -- Dispatch rewindW (litIdx = 0) -> litStart (litIdx = 1)
          have hdisp0 :
              satStep ⟨some .rewindW, s1, mkStk [] [] r1 [] w⟩ =
              some ⟨some .litStart, { s1 with b1 := none, litIdx := 1 }, mkStk [] [] r1 [] w⟩ := by
            simp [satStep_eq, satProg, hli1]
          let s1' : State := { s1 with b1 := none, litIdx := 1 }
          have he0' : EvalsToInTime satStep
              ⟨some .clauseStart, s, mkStk [] [] bits [] w⟩
              (some ⟨some .litStart, s1', mkStk [] [] r1 [] w⟩)
              (2 * l0.2 + 3) :=
            evalsChain he0 (evalsStep hdisp0) (by omega)
          -- Literal 1
          have hlit1 := evals_oneLit_spec false r1 w s1' (by simp)
          simp only [Bool.false_eq_true, ↓reduceIte] at hlit1
          cases hl1 : satLit r1 with
          | none =>
            rw [hl1] at hlit1; dsimp only at hlit1
            have hev : evalFormula w bits.length bits = false := by
              simp [evalFormula, bits, satFormula, satClause, hl0, hl1]
            rw [hev]
            rcases hlit1 with ⟨he1⟩
            exact ⟨evalsChain he0' he1 (by omega)⟩
          | some br2 =>
            rcases br2 with ⟨l1, r2⟩
            rw [hl1] at hlit1; dsimp only at hlit1
            have hlen1 := satLit_length_lt hl1
            by_cases hlt1 : l1.2 < w.length
            · rw [if_pos hlt1] at hlit1
              rcases hlit1 with ⟨s2, hli2, hcs2, ⟨he1⟩⟩
              have hli2' : s2.litIdx = 1 := by simpa [s1'] using hli2
              have hdisp1 :
                  satStep ⟨some .rewindW, s2, mkStk [] [] r2 [] w⟩ =
                  some ⟨some .litStart, { s2 with b1 := none, litIdx := 2 },
                    mkStk [] [] r2 [] w⟩ := by
                simp [satStep_eq, satProg, hli2']
              let s2' : State := { s2 with b1 := none, litIdx := 2 }
              have he1' : EvalsToInTime satStep
                  ⟨some .clauseStart, s, mkStk [] [] bits [] w⟩
                  (some ⟨some .litStart, s2', mkStk [] [] r2 [] w⟩)
                  (2 * l0.2 + 2 * l1.2 + 6) :=
                evalsChain he0' (evalsAppend he1 (evalsStep hdisp1)) (by omega)
              -- Literal 2
              have hlit2 := evals_oneLit_spec false r2 w s2' (by simp)
              simp only [Bool.false_eq_true, ↓reduceIte] at hlit2
              cases hl2 : satLit r2 with
              | none =>
                rw [hl2] at hlit2; dsimp only at hlit2
                have hev : evalFormula w bits.length bits = false := by
                  simp [evalFormula, bits, satFormula, satClause, hl0, hl1, hl2]
                rw [hev]
                rcases hlit2 with ⟨he2⟩
                exact ⟨evalsChain he1' he2 (by omega)⟩
              | some cr3 =>
                rcases cr3 with ⟨l2, r3⟩
                rw [hl2] at hlit2; dsimp only at hlit2
                have hlen2 := satLit_length_lt hl2
                by_cases hlt2 : l2.2 < w.length
                · rw [if_pos hlt2] at hlit2
                  rcases hlit2 with ⟨s3, hli3, hcs3, ⟨he2⟩⟩
                  have hli3' : s3.litIdx = 2 := by simpa [s2'] using hli3
                  have hcs3' :
                      s3.clauseSat = (satValue w l0 || satValue w l1 || satValue w l2) := by
                    rw [hcs3]; simp only [s2', hcs2, s1', hcs1]
                  have hclause : satClause bits = some ((l0, l1, l2), r3) := by
                    simp [satClause, hl0, hl1, hl2]
                  have hform :
                      satFormula bits.length bits =
                        (satFormula r3.length r3).map (fun cs => (l0, l1, l2) :: cs) := by
                    have hlen_bits : bits.length = rest0.length + 1 := rfl
                    rw [hlen_bits, satFormula_succ_cons,
                      show satClause (b0 :: rest0) = some ((l0, l1, l2), r3) from hclause]
                    simp only [Option.bind_some]
                    have hr3le : r3.length ≤ rest0.length := by
                      have : r3.length + 6 ≤ bits.length := satClause_length_lt hclause
                      simp [bits] at this
                      omega
                    rw [satFormula_fuel_eq hr3le (le_refl _)]
                  by_cases hsat : s3.clauseSat = true
                  · -- Clause satisfied: jump to clauseStart on r3 and apply IH
                    have hdisp2 :
                        satStep ⟨some .rewindW, s3, mkStk [] [] r3 [] w⟩ =
                        some ⟨some .clauseStart, { s3 with b1 := none }, mkStk [] [] r3 [] w⟩ := by
                      simp [satStep_eq, satProg, hli3', hsat]
                    have hok : clauseOk w w.length (l0, l1, l2) = true := by
                      simp [clauseOk, hlt0, hlt1, hlt2, ← hcs3', hsat]
                    have hev : evalFormula w bits.length bits = evalFormula w r3.length r3 := by
                      simp only [evalFormula, hform]
                      cases satFormula r3.length r3 with
                      | none => rfl
                      | some cs => simp [hok]
                    rw [hev]
                    have hr3n : r3.length ≤ n := by omega
                    rcases ih r3 w { s3 with b1 := none } hr3n with ⟨herest⟩
                    have hpre := evalsAppend he1' (evalsAppend he2 (evalsStep hdisp2))
                    exact ⟨evalsChain hpre herest (by omega)⟩
                  · -- Clause unsatisfied: reject
                    have hsatf : s3.clauseSat = false := Bool.eq_false_iff.mpr hsat
                    have hdisp2 :
                        satStep ⟨some .rewindW, s3, mkStk [] [] r3 [] w⟩ =
                        some ⟨some .clearIO, { s3 with b1 := none, res := false },
                          mkStk [] [] r3 [] w⟩ := by
                      simp [satStep_eq, satProg, hli3', hsatf, rejectStmt]
                    have hok : clauseOk w w.length (l0, l1, l2) = false := by
                      simp [clauseOk, ← hcs3', hsatf]
                    have hev : evalFormula w bits.length bits = false := by
                      simp only [evalFormula, hform]
                      cases satFormula r3.length r3 with
                      | none => rfl
                      | some cs => simp [hok]
                    rw [hev]
                    have hpre := evalsAppend he1' (evalsAppend he2 (evalsStep hdisp2))
                    exact ⟨evalsChain hpre
                      (evals_cleanup { s3 with b1 := none, res := false } [] [] r3 [] w)
                      (by simp; omega)⟩
                · -- l2 out of bounds
                  rw [if_neg hlt2] at hlit2
                  have hclause : satClause bits = some ((l0, l1, l2), r3) := by
                    simp [satClause, hl0, hl1, hl2]
                  have hev : evalFormula w bits.length bits = false := by
                    have hlen_bits : bits.length = rest0.length + 1 := rfl
                    rw [evalFormula, hlen_bits, satFormula_succ_cons,
                      show satClause (b0 :: rest0) = some ((l0, l1, l2), r3) from hclause]
                    simp only [Option.bind_some]
                    cases satFormula rest0.length r3 with
                    | none => rfl
                    | some cs => simp [clauseOk, hlt2]
                  rw [hev]
                  rcases hlit2 with ⟨he2⟩
                  exact ⟨evalsChain he1' he2 (by omega)⟩
            · -- l1 out of bounds
              rw [if_neg hlt1] at hlit1
              have hev : evalFormula w bits.length bits = false := by
                have hlen_bits : bits.length = rest0.length + 1 := rfl
                rw [evalFormula, hlen_bits, satFormula_succ_cons]
                cases hc : satClause (b0 :: rest0) with
                | none => rfl
                | some cr =>
                  rcases cr with ⟨c, rest⟩
                  have hc' : satLit r2 = some (c.2.2, rest) ∧ c.1 = l0 ∧ c.2.1 = l1 := by
                    simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq] at hc
                    rcases hc with ⟨⟨a, r1'⟩, ha, ⟨b, r2'⟩, hb, ⟨d, r3'⟩, hd, hpair⟩
                    rw [show satLit (b0 :: rest0) = some (l0, r1) from hl0] at ha
                    injection ha with ha'
                    injection ha' with ha1 ha2
                    subst ha1 ha2
                    rw [hl1] at hb
                    injection hb with hb'
                    injection hb' with hb1 hb2
                    subst hb1 hb2
                    injection hpair with hcp hrp
                    subst hcp hrp
                    exact ⟨hd, rfl, rfl⟩
                  simp only [Option.bind_some]
                  cases satFormula rest0.length rest with
                  | none => rfl
                  | some cs => simp [clauseOk, hc'.2.2, hlt1]
              rw [hev]
              rcases hlit1 with ⟨he1⟩
              exact ⟨evalsChain he0' he1 (by omega)⟩
        · -- l0 out of bounds
          rw [if_neg hlt0] at hlit0
          have hev : evalFormula w bits.length bits = false := by
            have hlen_bits : bits.length = rest0.length + 1 := rfl
            rw [evalFormula, hlen_bits, satFormula_succ_cons]
            cases hc : satClause (b0 :: rest0) with
            | none => rfl
            | some cr =>
              rcases cr with ⟨c, rest⟩
              have hc1 : c.1 = l0 := by
                simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq] at hc
                rcases hc with ⟨⟨a, r1'⟩, ha, ⟨b, r2'⟩, hb, ⟨d, r3'⟩, hd, hpair⟩
                rw [show satLit (b0 :: rest0) = some (l0, r1) from hl0] at ha
                injection ha with ha'
                injection ha' with ha1 ha2
                subst ha1 ha2
                injection hpair with hcp hrp
                subst hcp hrp
                rfl
              simp only [Option.bind_some]
              cases satFormula rest0.length rest with
              | none => rfl
              | some cs => simp [clauseOk, hc1, hlt0]
          rw [hev]
          rcases hlit0 with ⟨he0⟩
          exact ⟨evalsMono he0 (by omega)⟩

/- ## Full end-to-end execution bound -/

private lemma satTM_outputs (p : List Bool × List Bool) :
    Nonempty (EvalsToInTime satStep
      ⟨some .decodeX, initState, mkStk (BitstringEncoding.bitEncode p) [] [] [] []⟩
      (some ⟨none, initState, mkStk [satR p] [] [] [] []⟩)
      (6 * p.1.length + 3 * p.2.length + 15)) := by
  rcases p with ⟨x, w⟩
  dsimp only
  have henc : BitstringEncoding.bitEncode (x, w) =
      delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w := rfl
  rw [henc]
  rcases exists_evals_decodeX x (BitstringEncoding.bitEncode w) [] initState with ⟨s1, ⟨hdX⟩⟩
  simp only [List.append_nil] at hdX
  rcases exists_evals_decodeW w x.reverse [] s1 with ⟨s2, ⟨hdW⟩⟩
  simp only [List.append_nil] at hdW
  have hdec : EvalsToInTime satStep
      ⟨some .decodeX, initState,
        mkStk (delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w) [] [] [] []⟩
      (some ⟨some .checkLenInit, s2, mkStk [] x.reverse [] w.reverse []⟩)
      (x.length + w.length + 2) :=
    evalsChain hdX hdW (by omega)
  cases hwr : w.reverse with
  | nil =>
    have hw0 : w = [] := by
      have : w.reverse.reverse = [].reverse := congrArg List.reverse hwr
      simpa using this
    subst hw0
    have hRf : satR (x, []) = false := by simp [satR]
    rw [hRf]
    have hstep :
        satStep ⟨some .checkLenInit, s2, mkStk [] x.reverse [] [] []⟩ =
        some ⟨some .clearIO, { s2 with b1 := none, res := false }, mkStk [] x.reverse [] [] []⟩ := by
      simp [satStep_eq, satProg, rejectStmt]
    have hcl := evalsStepTrans hstep
      (evals_cleanup { s2 with b1 := none, res := false } [] x.reverse [] [] [])
    exact ⟨evalsChain hdec hcl (by simp; omega)⟩
  | cons b0 wr =>
    rw [hwr] at hdec
    have hw_eq : wr.reverse ++ [b0] = w := by
      have h1 : (b0 :: wr).reverse = w := by rw [← hwr, List.reverse_reverse]
      simpa using h1
    have hwlen : w.length = wr.length + 1 := by
      have := congrArg List.length hwr
      simp at this
      omega
    have hstep :
        satStep ⟨some .checkLenInit, s2, mkStk [] x.reverse [] (b0 :: wr) []⟩ =
        some ⟨some .checkLenLoop, { s2 with b1 := some b0 }, mkStk [] x.reverse [] wr [b0]⟩ := by
      simp [satStep_eq, satProg]
    let s3 : State := { s2 with b1 := some b0 }
    by_cases hlen_eq : x.reverse.length = wr.length
    · have hw_match : w.length = x.length + 1 := by simp at hlen_eq; omega
      rw [satR_eq_evalFormula x w hw_match]
      rcases exists_evals_checkLenLoop_eq x.reverse [] wr [b0] s3 hlen_eq with ⟨s4, ⟨hloop⟩⟩
      simp only [List.reverse_reverse, List.append_nil, hw_eq] at hloop
      rcases evals_formula_aux x.length x w s4 (le_refl _) with ⟨hform⟩
      have hrest : EvalsToInTime satStep
          ⟨some .checkLenInit, s2, mkStk [] x.reverse [] (b0 :: wr) []⟩
          (some ⟨none, initState, mkStk [evalFormula w x.length x] [] [] [] []⟩)
          (3 * x.length + w.length + 12) :=
        evalsChain (evalsStepTrans hstep hloop) hform (by simp; omega)
      exact ⟨evalsChain hdec hrest (by omega)⟩
    · have hw_ne : w.length ≠ x.length + 1 := by simp at hlen_eq; omega
      have hRf : satR (x, w) = false := by simp [satR, hw_ne]
      rw [hRf]
      have hloop := evals_checkLenLoop_ne x.reverse [] wr [b0] s3 hlen_eq
      exact ⟨evalsChain hdec (evalsStepTrans hstep hloop) (by simp; omega)⟩

private theorem isPolyTime_satR : IsPolyTime satR := by
  refine ⟨{
    tm := satTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 14 + Polynomial.X
    outputsFun := fun p => by
      have h := Classical.choice (satTM_outputs p)
      have hpoly :
          (Polynomial.C 14 + Polynomial.X).eval (BitstringEncoding.bitEncode p).length =
            6 * p.1.length + 3 * p.2.length + 15 := by
        simp [bitEncode_pair_length]
        omega
      refine ⟨⟨h.steps, ?_⟩, h.steps_le_m.trans (le_of_eq hpoly.symm)⟩
      have hEq :
          (flip bind satStep)^[h.steps]
            (some (⟨some .decodeX, initState,
              mkStk (BitstringEncoding.bitEncode p) [] [] [] []⟩ : SatCfg)) =
            some (⟨none, initState, mkStk [satR p] [] [] [] []⟩ : SatCfg) :=
        h.evals_in_steps
      refine Eq.trans ?_ (Eq.trans hEq ?_)
      · congr 2
        unfold initList satTM
        congr 1
        funext k; fin_cases k <;> simp [BitstringEncoding.bitEncode, BitstringEncoding.toEncoding]
      · symm
        change (some (haltList satTM [satR p]) : Option SatCfg) = _
        congr 1
        unfold haltList satTM
        congr 1
        funext k; fin_cases k <;> simp
  }⟩

private lemma bool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H1 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H1
  extract_lets Lit' Clause' unary' lit' clause' formula' R'
  have hl : ∀ bits, lit' bits = satLit bits := fun bits => by
    cases bits <;> rfl
  have hc : ∀ bits, clause' bits = satClause bits := fun bits => by
    simp only [clause', satClause, Option.bind_eq_bind]
    rw [hl bits]
    cases satLit bits with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      rw [hl a.2]
      cases satLit a.2 with
      | none => rfl
      | some b =>
        simp only [Option.bind_some, hl b.2]
        cases satLit b.2 <;> rfl
  have hf : ∀ k bits, formula' k bits = satFormula k bits := fun k => by
    induction k with
    | zero => intro bits; rfl
    | succ k ih =>
      intro bits
      change (if bits.isEmpty then some [] else
          (clause' bits).bind fun cr => (formula' k cr.2).bind fun cs => some (cr.1 :: cs)) =
        (if bits.isEmpty then some [] else
          (satClause bits).bind fun cr => (satFormula k cr.2).bind fun cs => some (cr.1 :: cs))
      split
      · rfl
      · rw [hc bits]
        cases satClause bits with
        | none => rfl
        | some cr =>
          simp only [Option.bind_some, ih]
          cases satFormula k cr.2 <;> rfl
  have hR : R' = satR := by
    funext ⟨x, w⟩
    simp only [R', satR, satValue, hf]
    cases satFormula x.length x with
    | none => simp only [Bool.and_false]
    | some cs =>
      apply bool_eq_of_iff
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      exact Iff.rfl
  rw [hR]
  exact isPolyTime_satR

end SatVerifierTM2

theorem IntegratedResearch.sat_verifier_official : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H1 :=
  SatVerifierTM2.solution


/- Upstream lefttosolve2/open-math-agents/proofs/ComplexityTheory.P_ne_NP.R4.H1.R1.H1.lean; blob d3de058d3bc0389f6dd0f69e084b10fb12568176. Original notices preserved. -/

-- Credit: @Oceanswave

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R1.H1`

Proves Yao's averaging principle for probabilistic one-way function inverters by fiberwise
summation (`Fintype.sum_prod_type_right`) over fixed coin strings `r : Fin m → Bool` and strict
inequality summation over the nonempty finite space `Fin m → Bool`.
-/

theorem IntegratedResearch.averaging_official : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H1 := by
  intro f invert n m q hdet
  have h2n : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h2nm : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  rw [div_lt_iff₀ h2nm]
  have hcard :
      ((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
        let y := f (List.ofFn sample.1)
        f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) =
      ∑ r : Fin m → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) := by
    have hnat :
        (Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
          let y := f (List.ofFn sample.1)
          f (invert (n, y, List.ofFn sample.2)) = y).card =
        ∑ r : Fin m → Bool,
          (Finset.univ.filter fun x : Fin n → Bool =>
            let y := f (List.ofFn x)
            f (invert (n, y, List.ofFn r)) = y).card := by
      simp only [Finset.card_filter]
      exact Fintype.sum_prod_type_right _
    rw [hnat, Nat.cast_sum]
  rw [hcard]
  have hlt :
      ∑ r : Fin m → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) <
      ∑ _r : Fin m → Bool, q * (2 : ℚ) ^ n := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro r _
    exact (div_lt_iff₀ h2n).mp (hdet r)
  have hconst : (∑ _r : Fin m → Bool, q * (2 : ℚ) ^ n) = q * (2 : ℚ) ^ (n + m) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  rw [← hconst]
  exact hlt

namespace IntegratedResearch
open ComplexityTheory StructuralPNP Turing

theorem explicit_sat_hard_implies_separation
    (h : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H2) :
    P ≠ NP :=
  OMA.R_ComplexityTheory_P_ne_NP_R1.main r1_h1
    (OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.main sat_verifier_official h)

theorem explicit_sat_positive_from_a (ha : PositiveA) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H2 :=
  fun h => explicit_sat_hard_implies_separation h (positive_a_iff.mp ha)

theorem deterministic_advice_excluded (hc : PositiveC) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2 :=
  fun h => inversion_positive_excludes_one_way hc
    (OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.main averaging_official h)

theorem weak_security_excluded (hc : PositiveC) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1 := by
  rintro ⟨f,c,hf,security⟩
  obtain ⟨invert, hi, correct⟩ := hc f hf
  obtain ⟨N, lower⟩ := security invert 0 hi
  let n := N+1
  have hn : N ≤ n := by omega
  have hp : 0 < n := by omega
  have bad := lower n hn
  have allSamples (z : (Fin n → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool)) :
      f (invert (n, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) := by
    have empty : List.ofFn z.2 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [empty]
    exact correct n z.1
  have hfilter :
      (Finset.univ.filter fun z : (Fin n → Bool) × (Fin ((0 : Polynomial ℕ).eval n) → Bool) =>
        let y := f (List.ofFn z.1)
        f (invert (n,y,List.ofFn z.2)) ≠ y) = ∅ := by
    ext z
    constructor
    · intro hz
      exact False.elim ((Finset.mem_filter.mp hz).2 (allSamples z))
    · intro hz
      simp at hz
  rw [hfilter] at bad
  simp only [Finset.card_empty, Nat.cast_zero, zero_div] at bad
  have pos : (0 : ℚ) < 1 / (n : ℚ)^c := by positivity
  exact (not_le_of_gt pos) bad

end IntegratedResearch



namespace StructuralPNP

/-- Each clause is a sparse vector with one entry per literal occurrence.
A valid Boolean assignment is evaluated using its complementary coordinates. -/
def orthogonalCheck (a : Nat → Bool) : List (RClause Nat) → Bool
  | [] => true
  | c :: F => decide (1 ≤ geoScore a c) && orthogonalCheck a F

/-- Candidate verification, not existential search. -/
theorem orthogonal_check_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    orthogonalCheck a F = true ↔ cnfHolds a F := by
  induction F with
  | nil => simp [orthogonalCheck, cnfHolds]
  | cons c F ih =>
    simp only [orthogonalCheck, Bool.and_eq_true, decide_eq_true_eq,
      geo_score_positive, ih]
    constructor
    · rintro ⟨hc, hF⟩ d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact hc
      · exact hF d h
    · intro h
      exact ⟨h c (by simp), fun d hd => h d (List.mem_cons_of_mem c hd)⟩

def orthLiteralCount : List (RClause Nat) → Nat
  | [] => 0
  | c :: F => c.length + orthLiteralCount F

/-- Structural full-scan cost: one charge per clause and literal. -/
def orthCheckCost : List (RClause Nat) → Nat
  | [] => 0
  | c :: F => 1 + c.length + orthCheckCost F

def orthConversionCost (n : Nat) (F : List (RClause Nat)) : Nat :=
  2*n + F.length + orthLiteralCount F

theorem orth_check_cost_exact (F : List (RClause Nat)) :
    orthCheckCost F = F.length + orthLiteralCount F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [orthCheckCost, orthLiteralCount, List.length_cons, ih]
    omega

theorem conversion_ge_check (n m r : Nat) :
    m+r ≤ 2*n+m+r := by omega

theorem conversion_ge_actual_scan (n : Nat) (F : List (RClause Nat)) :
    orthCheckCost F ≤ orthConversionCost n F := by
  rw [orth_check_cost_exact]
  exact conversion_ge_check n F.length (orthLiteralCount F)

theorem orthogonal_exists_exact (F : List (RClause Nat)) :
    (∃ a, orthogonalCheck a F = true) ↔ geoFeasible F := by
  rw [geo_cnf_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,(orthogonal_check_exact a F).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(orthogonal_check_exact a F).mpr h⟩

/-- If a genuine decision algorithm has this bound, the combined
structural charge is linear. This does not establish that premise. -/
theorem conversion_decision_linear (n m r t : Nat)
    (h : t ≤ 2*n+m+r) :
    (2*n+m+r)+t ≤ 4*(n+m+r+1) := by omega

/-- The full enumeration charge need not be dominated by conversion. -/
theorem exhaustive_charge_not_dominated :
    ¬ (∀ n m r : Nat, 2^n*(m+r) ≤ 2*n+m+r) := by
  intro h
  have hh := h 4 1 4
  norm_num at hh


end StructuralPNP



namespace StructuralPNP

/-- A forbidden orthogonal subspace restricted to Boolean cube vertices. -/
noncomputable def forbiddenVertices {n : Nat} (C : RClause (Fin n)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun a => ¬ clauseHolds a C)

noncomputable def forbiddenUnion {n : Nat} :
    List (RClause (Fin n)) → Finset (Fin n → Bool)
  | [] => ∅
  | C :: F => forbiddenVertices C ∪ forbiddenUnion F

noncomputable def forbiddenBudget {n : Nat} :
    List (RClause (Fin n)) → Nat
  | [] => 0
  | C :: F => (forbiddenVertices C).card + forbiddenBudget F

theorem forbidden_vertex_exact {n : Nat} (C : RClause (Fin n))
    (a : Fin n → Bool) :
    a ∈ forbiddenVertices C ↔ ¬ clauseHolds a C := by
  classical
  simp [forbiddenVertices]

theorem forbidden_union_exact {n : Nat} (F : List (RClause (Fin n)))
    (a : Fin n → Bool) :
    a ∉ forbiddenUnion F ↔ cnfHolds a F := by
  classical
  induction F with
  | nil => simp [forbiddenUnion,cnfHolds]
  | cons C F ih =>
    rw [forbiddenUnion, Finset.mem_union, not_or, forbidden_vertex_exact,
      not_not, ih]
    constructor
    · rintro ⟨hC,hF⟩ d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact hC
      · exact hF d h
    · intro h
      exact ⟨h C (by simp), fun d hd => h d (List.mem_cons_of_mem C hd)⟩

theorem forbidden_union_card_bound {n : Nat} (F : List (RClause (Fin n))) :
    (forbiddenUnion F).card ≤ forbiddenBudget F := by
  classical
  induction F with
  | nil => simp [forbiddenUnion,forbiddenBudget]
  | cons C F ih =>
    rw [forbiddenUnion,forbiddenBudget]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Sufficient existence criterion: a strict upper bound on the union
of orthogonal forbidden vertices is smaller than the Boolean cube.
No assignment is required in the hypothesis. -/
theorem existence_from_forbidden_budget {n : Nat}
    (F : List (RClause (Fin n)))
    (h : forbiddenBudget F < 2^n) :
    ∃ a : Fin n → Bool, cnfHolds a F := by
  classical
  by_contra hn
  have hall : forbiddenUnion F = Finset.univ := by
    ext a
    simp only [Finset.mem_univ, iff_true]
    by_contra ha
    exact hn ⟨a,(forbidden_union_exact F a).mp ha⟩
  have hsize : (forbiddenUnion F).card = 2^n := by
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hb := forbidden_union_card_bound F
  omega

/-- Exact coverage equivalence, independent of the sufficient budget. -/
theorem existence_iff_noncoverage {n : Nat} (F : List (RClause (Fin n))) :
    (∃ a : Fin n → Bool, cnfHolds a F) ↔
    forbiddenUnion F ≠ Finset.univ := by
  classical
  constructor
  · rintro ⟨a,ha⟩ h
    have hm : a ∉ forbiddenUnion F := (forbidden_union_exact F a).mpr ha
    rw [h] at hm
    exact hm (Finset.mem_univ a)
  · intro h
    by_contra hn
    apply h
    ext a
    simp only [Finset.mem_univ, iff_true]
    by_contra ha
    exact hn ⟨a,(forbidden_union_exact F a).mp ha⟩


end StructuralPNP


namespace StructuralPNP

/-- Exact overlap accounting; no disjointness hypothesis. -/
theorem forbidden_overlap_recurrence {n : Nat}
    (C : RClause (Fin n)) (F : List (RClause (Fin n))) :
    (forbiddenUnion (C :: F)).card +
      (forbiddenVertices C ∩ forbiddenUnion F).card =
      (forbiddenVertices C).card + (forbiddenUnion F).card := by
  classical
  rw [forbiddenUnion]
  exact Finset.card_union_add_card_inter _ _

/-- Every intersection of forbidden clause regions is precisely the
conjunction of their false-literal constraints. -/
theorem forbidden_intersection_exact {n : Nat}
    (C D : RClause (Fin n)) (a : Fin n → Bool) :
    a ∈ forbiddenVertices C ∩ forbiddenVertices D ↔
      ∀ l ∈ C ++ D, a l.1 ≠ l.2 := by
  classical
  rw [Finset.mem_inter, forbidden_vertex_exact, forbidden_vertex_exact]
  simp only [clauseHolds, not_exists, not_and, List.mem_append]
  constructor
  · rintro ⟨hc, hd⟩ l (hl | hl)
    · exact hc l hl
    · exact hd l hl
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩

end StructuralPNP


/-
  Strong reduction of CNF formulas, in pure Lean 4 (no Mathlib).

  Contents
  --------
  * `CNF`, `evalClause`, `evalFormula`
  * `strongReduce`  : fixed-point loop of tautology removal, literal
                      deduplication and unit propagation
  * `strongReduce_sat` : satisfiability is preserved
  * `strongResidual` : number of free variables after the reduction
  * `formulaBitLength` : encoded size of a formula, never increased
  * `runtimeBound` and `conditional_polynomial` : under the hypothesis
    `strongResidual F ≤ log2 (n + 2)` and a polynomial bound on the size of
    the reduced formula, the runtime bound is itself polynomial.

  No `axiom` declarations and no `sorry`.
-/

namespace StrongReduction

/-! ## 1. Literals -/

inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
  deriving DecidableEq, Repr

namespace Lit

/-- The variable a literal talks about. -/
def var (l : Lit) : Nat :=
  match l with
  | pos v => v
  | neg v => v

/-- The complementary literal. -/
def flip (l : Lit) : Lit :=
  match l with
  | pos v => neg v
  | neg v => pos v

/-- The Boolean value that makes the literal true. -/
def pol (l : Lit) : Bool :=
  match l with
  | pos _ => true
  | neg _ => false

/-- Truth value of a literal under an assignment. -/
def eval (l : Lit) (a : Nat → Bool) : Bool :=
  match l with
  | pos v => a v
  | neg v => !(a v)

theorem eval_flip (a : Nat → Bool) (l : Lit) : (flip l).eval a = !(l.eval a) := by
  cases l <;> simp [flip, eval]

theorem flip_flip (l : Lit) : flip (flip l) = l := by
  cases l <;> rfl

end Lit

/-! ## 2. Boolean helpers -/

theorem or_eq_true {p q : Bool} : (p || q) = true ↔ p = true ∨ q = true := by
  cases p <;> cases q <;> simp

theorem and_eq_true {p q : Bool} : (p && q) = true ↔ p = true ∧ q = true := by
  cases p <;> cases q <;> simp

theorem and_assoc_bool (p q r : Bool) : ((p && q) && r) = (p && (q && r)) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem true_and_bool (p : Bool) : (true && p) = p := by cases p <;> rfl

/-! ## 3. Formulas and their evaluation -/

abbrev Clause := List Lit
abbrev CNF := List Clause

/-- A clause is true when one of its literals is true. -/
def evalClause (a : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => l.eval a || evalClause a ls

/-- A formula is true when all of its clauses are true. -/
def evalFormula (a : Nat → Bool) : CNF → Bool
  | [] => true
  | c :: cs => evalClause a c && evalFormula a cs

/-- A formula is satisfiable when some assignment makes it true. -/
def Satisfiable (F : CNF) : Prop := ∃ a : Nat → Bool, evalFormula a F = true

theorem evalClause_single (a : Nat → Bool) (l : Lit) : evalClause a [l] = l.eval a := by
  simp [evalClause]

/-! ### Membership -/

/-- Membership of a literal in a clause. -/
def MemLit (x : Lit) : Clause → Prop
  | [] => False
  | y :: ys => x = y ∨ MemLit x ys

/-- Membership of a clause in a formula. -/
def MemC (c : Clause) : CNF → Prop
  | [] => False
  | d :: ds => c = d ∨ MemC c ds

/-- Membership of a literal in a list of literals. -/
def MemL (x : Lit) : List Lit → Prop
  | [] => False
  | y :: ys => x = y ∨ MemL x ys

/-! ## 4. Pointwise characterisations -/

theorem evalClause_iff (a : Nat → Bool) (c : Clause) :
    evalClause a c = true ↔ ∃ m, MemLit m c ∧ m.eval a = true := by
  induction c with
  | nil => simp [evalClause, MemLit]
  | cons l ls ih =>
      rw [evalClause, or_eq_true]
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨l, Or.inl rfl, h⟩
        · rcases ih.mp h with ⟨m, hm, hv⟩
          exact ⟨m, Or.inr hm, hv⟩
      · rintro ⟨m, hm, hv⟩
        rcases hm with hm | hm
        · exact Or.inl (by rw [← hm]; exact hv)
        · exact Or.inr (ih.mpr ⟨m, hm, hv⟩)

theorem evalFormula_iff (a : Nat → Bool) (F : CNF) :
    evalFormula a F = true ↔ ∀ c, MemC c F → evalClause a c = true := by
  induction F with
  | nil => simp [evalFormula, MemC]
  | cons c cs ih =>
      rw [evalFormula, and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩ d (hd | hd)
        · rw [hd]; exact h1
        · exact (ih.mp h2) d hd
      · intro h
        exact ⟨h c (Or.inl rfl), ih.mpr (fun d hd => h d (Or.inr hd))⟩

/-- A clause in a true formula is true. -/
theorem evalClause_of_mem {a : Nat → Bool} {F : CNF} (hF : evalFormula a F = true)
    {c : Clause} (hc : MemC c F) : evalClause a c = true :=
  (evalFormula_iff a F).mp hF c hc

/-! ## 5. Literal membership test and deduplication -/

def memLit (l : Lit) : Clause → Bool
  | [] => false
  | x :: xs => decide (x = l) || memLit l xs

theorem memLit_iff (l : Lit) (c : Clause) : memLit l c = true ↔ MemLit l c := by
  induction c with
  | nil => simp [memLit, MemLit]
  | cons x xs ih =>
      rw [memLit, or_eq_true, decide_eq_true_iff]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (ih.mp h)
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (ih.mpr h)

/-- Remove repeated occurrences of a literal from a clause. -/
def dedup : Clause → Clause
  | [] => []
  | l :: ls =>
      match memLit l ls with
      | true => dedup ls
      | false => l :: dedup ls

theorem evalClause_dedup (a : Nat → Bool) (c : Clause) :
    evalClause a (dedup c) = evalClause a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      cases hm : memLit l ls with
      | true =>
          have hmem : MemLit l ls := (memLit_iff l ls).mp hm
          simp only [dedup, hm, evalClause, ih]
          by_cases hla : l.eval a = true
          · have h2 : evalClause a ls = true :=
              (evalClause_iff a ls).mpr ⟨l, hmem, hla⟩
            simp [hla, h2]
          · simp [hla]
      | false =>
          simp only [dedup, hm, evalClause, ih]

/-! ## 6. Tautologies -/

def hasFlip (l : Lit) : Clause → Bool
  | [] => false
  | x :: xs =>
      match decide (x = Lit.flip l) with
      | true => true
      | false => hasFlip l xs

theorem hasFlip_iff (l : Lit) (c : Clause) :
    hasFlip l c = true ↔ MemLit (Lit.flip l) c := by
  induction c with
  | nil => simp [hasFlip, MemLit]
  | cons x xs ih =>
      cases hd : decide (x = Lit.flip l) with
      | true =>
          have hxe : x = Lit.flip l := of_decide_eq_true hd
          simp only [hasFlip, hd]
          exact ⟨fun _ => Or.inl hxe.symm, fun _ => trivial⟩
      | false =>
          have hxn : ¬ (x = Lit.flip l) := of_decide_eq_false hd
          simp only [hasFlip, hd, ih]
          exact ⟨fun h => Or.inr h,
                 fun h => h.resolve_left (fun h1 => hxn h1.symm)⟩

/-- A clause is a tautology when it contains a literal and its complement. -/
def isTaut : Clause → Bool
  | [] => false
  | l :: ls =>
      match hasFlip l ls with
      | true => true
      | false => isTaut ls

theorem evalClause_of_hasFlip (a : Nat → Bool) (l : Lit) (c : Clause)
    (h : hasFlip l c = true) : (l.eval a || evalClause a c) = true := by
  have hmem : MemLit (Lit.flip l) c := (hasFlip_iff l c).mp h
  cases hla : l.eval a with
  | true => simp
  | false =>
      have h2 : evalClause a c = true :=
        (evalClause_iff a c).mpr
          ⟨Lit.flip l, hmem, by rw [Lit.eval_flip, hla]; rfl⟩
      simp [h2]

theorem evalClause_of_isTaut (a : Nat → Bool) (c : Clause) (h : isTaut c = true) :
    evalClause a c = true := by
  induction c with
  | nil => simp [isTaut] at h
  | cons l ls ih =>
      cases hf : hasFlip l ls with
      | true =>
          simp only [evalClause]
          exact evalClause_of_hasFlip a l ls hf
      | false =>
          simp only [isTaut, hf] at h
          simp only [evalClause, ih h]
          cases l.eval a <;> rfl

/-- Tautology removal plus literal deduplication. -/
def normalize : CNF → CNF
  | [] => []
  | c :: cs =>
      match isTaut c with
      | true => normalize cs
      | false => dedup c :: normalize cs

theorem evalFormula_append (a : Nat → Bool) (x y : CNF) :
    evalFormula a (x ++ y) = (evalFormula a x && evalFormula a y) := by
  induction x with
  | nil => simp [evalFormula]
  | cons c cs ih =>
      rw [List.cons_append, evalFormula, evalFormula, ih, and_assoc_bool]

theorem evalFormula_normalize (a : Nat → Bool) (F : CNF) :
    evalFormula a (normalize F) = evalFormula a F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      cases ht : isTaut c with
      | true =>
          have h1 : evalClause a c = true := evalClause_of_isTaut a c ht
          simp only [normalize, ht]
          rw [ih]
          simp only [evalFormula, h1, true_and_bool]
      | false =>
          simp only [normalize, ht, evalFormula, ih, evalClause_dedup]

theorem normalize_sat (F : CNF) : Satisfiable F ↔ Satisfiable (normalize F) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [evalFormula_normalize]; exact ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [evalFormula_normalize] at ha; exact ha⟩

/-! ## 7. Substitution of a unit literal -/

def removeLit (l : Lit) : Clause → Clause
  | [] => []
  | x :: xs =>
      match decide (x = l) with
      | true => removeLit l xs
      | false => x :: removeLit l xs

theorem MemLit.of_removeLit (l x : Lit) (c : Clause) :
    MemLit x (removeLit l c) → MemLit x c := by
  induction c with
  | nil => simp [removeLit, MemLit]
  | cons y ys ih =>
      intro h
      cases hd : decide (y = l) with
      | true =>
          simp only [removeLit, hd] at h
          exact Or.inr (ih h)
      | false =>
          simp only [removeLit, hd] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (ih h)

theorem MemLit.ne_of_removeLit (l x : Lit) (c : Clause) :
    MemLit x (removeLit l c) → x ≠ l := by
  induction c with
  | nil => simp [removeLit, MemLit]
  | cons y ys ih =>
      intro h
      cases hd : decide (y = l) with
      | true =>
          simp only [removeLit, hd] at h
          exact ih h
      | false =>
          have hyn : ¬ (y = l) := of_decide_eq_false hd
          simp only [removeLit, hd] at h
          rcases h with h | h
          · rw [h]; exact hyn
          · exact ih h

/-- Removing the literals falsified by `l.eval a = true` keeps a true clause true. -/
theorem evalClause_remove (a : Nat → Bool) (l : Lit) (hl : l.eval a = true) (c : Clause) :
    evalClause a c = true → evalClause a (removeLit (Lit.flip l) c) = true := by
  induction c with
  | nil =>
      intro h
      rw [evalClause] at h
      exact absurd h (by simp)
  | cons x xs ih =>
      intro h
      rw [evalClause] at h
      cases hx : decide (x = Lit.flip l) with
      | true =>
          have hxe : x = Lit.flip l := of_decide_eq_true hx
          simp only [removeLit, hx]
          rcases or_eq_true.mp h with h1 | h1
          · rw [hxe, Lit.eval_flip, hl] at h1
            simp at h1
          · exact ih h1
      | false =>
          simp only [removeLit, hx, evalClause]
          rcases or_eq_true.mp h with h1 | h1
          · rw [h1]; rfl
          · rw [ih h1]
            cases x.eval a <;> rfl

/-- Substitute a unit literal: drop the complementary literal everywhere. -/
def substFormula (l : Lit) : CNF → CNF
  | [] => []
  | c :: cs => removeLit (Lit.flip l) c :: substFormula l cs

theorem evalFormula_subst (a : Nat → Bool) (l : Lit) (hl : l.eval a = true) (F : CNF) :
    evalFormula a F = true → evalFormula a (substFormula l F) = true := by
  induction F with
  | nil => intro _; rfl
  | cons c cs ih =>
      intro h
      rw [evalFormula, and_eq_true] at h
      simp only [substFormula, evalFormula, and_eq_true]
      exact ⟨evalClause_remove a l hl c h.1, ih h.2⟩

/-- Assign a value to one variable, keeping the rest. -/
def assignWith (v : Nat) (b : Bool) (a : Nat → Bool) : Nat → Bool :=
  fun w => if w = v then b else a w

theorem Lit.eval_self_assign (l : Lit) (a : Nat → Bool) :
    l.eval (assignWith l.var l.pol a) = true := by
  cases l <;> simp [eval, var, pol, assignWith]

theorem Lit.eval_assign_ne {m l : Lit} (a : Nat → Bool) (h : m.var ≠ l.var) :
    m.eval (assignWith l.var l.pol a) = m.eval a := by
  cases m <;> cases l <;> simp_all [eval, var, assignWith]

theorem evalClause_subst_rev (a : Nat → Bool) (l : Lit) (c : Clause) :
    evalClause a (removeLit (Lit.flip l) c) = true →
    evalClause (assignWith l.var l.pol a) c = true := by
  intro h
  rw [evalClause_iff] at h ⊢
  obtain ⟨m, hm, hv⟩ := h
  have hmc : MemLit m c := MemLit.of_removeLit (Lit.flip l) m c hm
  have hne : m ≠ Lit.flip l := MemLit.ne_of_removeLit (Lit.flip l) m c hm
  refine ⟨m, hmc, ?_⟩
  by_cases hvar : m.var = l.var
  · have hml : m = l := by
      cases m <;> cases l <;> simp_all [Lit.var, Lit.flip]
    rw [hml]
    exact Lit.eval_self_assign l a
  · rw [Lit.eval_assign_ne a hvar]
    exact hv

theorem evalFormula_subst_rev (a : Nat → Bool) (l : Lit) (F : CNF) :
    evalFormula a (substFormula l F) = true →
    evalFormula (assignWith l.var l.pol a) F = true := by
  induction F with
  | nil => intro _; rfl
  | cons c cs ih =>
      intro h
      simp only [substFormula] at h
      rw [evalFormula, and_eq_true] at h
      rw [evalFormula, and_eq_true]
      exact ⟨evalClause_subst_rev a l c h.1, ih h.2⟩

/-! ## 8. Propagating every unit literal at once -/

def unitOf : Clause → List Lit
  | [l] => [l]
  | _ => []

def units : CNF → List Lit
  | [] => []
  | c :: cs => unitOf c ++ units cs

theorem MemL.append {x : Lit} {u v : List Lit} :
    MemL x (u ++ v) ↔ MemL x u ∨ MemL x v := by
  induction u with
  | nil => simp [MemL]
  | cons y ys ih =>
      simp only [List.cons_append, MemL, ih]
      exact or_assoc.symm

theorem unitOf_spec {l : Lit} {c : Clause} (h : MemL l (unitOf c)) : c = [l] := by
  cases c with
  | nil => simp [unitOf, MemL] at h
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [unitOf, MemL] at h
          rcases h with h | h
          · rw [h]
          · exact absurd h (by simp)
      | cons y ys => simp [unitOf, MemL] at h

theorem units_mem {l : Lit} {F : CNF} (h : MemL l (units F)) : MemC [l] F := by
  induction F with
  | nil => simp [units, MemL] at h
  | cons c cs ih =>
      rw [units, MemL.append] at h
      rcases h with h | h
      · exact Or.inl (unitOf_spec h).symm
      · exact Or.inr (ih h)

/-- A unit clause of a true formula has a true literal. -/
theorem unit_eval {a : Nat → Bool} {F : CNF} (hF : evalFormula a F = true)
    {l : Lit} (hl : MemL l (units F)) : l.eval a = true := by
  have hc : MemC [l] F := units_mem hl
  have h1 : evalClause a [l] = true := evalClause_of_mem hF hc
  rw [evalClause_single] at h1
  exact h1

def substAllAux : List Lit → CNF → CNF
  | [], F => F
  | l :: ls, F => substAllAux ls (substFormula l F)

def substAll (F : CNF) : CNF := substAllAux (units F) F

theorem substAllAux_fwd (us : List Lit) (F : CNF) (a : Nat → Bool)
    (hF : evalFormula a F = true) (hu : ∀ l, MemL l us → l.eval a = true) :
    evalFormula a (substAllAux us F) = true := by
  induction us generalizing F with
  | nil => exact hF
  | cons l ls ih =>
      exact ih (substFormula l F)
        (evalFormula_subst a l (hu l (Or.inl rfl)) F hF)
        (fun l' h' => hu l' (Or.inr h'))

theorem substAllAux_bwd (us : List Lit) (F : CNF) :
    Satisfiable (substAllAux us F) → Satisfiable F := by
  induction us generalizing F with
  | nil => exact id
  | cons l ls ih =>
      rintro ⟨a, ha⟩
      obtain ⟨a', ha'⟩ := ih (substFormula l F) ⟨a, ha⟩
      exact ⟨assignWith l.var l.pol a', evalFormula_subst_rev a' l F ha'⟩

theorem substAll_sat (F : CNF) : Satisfiable F ↔ Satisfiable (substAll F) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, substAllAux_fwd (units F) F a ha (fun l hl => unit_eval ha hl)⟩
  · rintro ⟨a, ha⟩
    exact substAllAux_bwd (units F) F ⟨a, ha⟩

/-! ## 9. The reduction step and its fixed point loop -/

/-- One reduction round: normalize, then propagate all unit literals. -/
def step (F : CNF) : CNF := substAll (normalize F)

theorem step_sat (F : CNF) : Satisfiable F ↔ Satisfiable (step F) := by
  constructor
  · intro h
    exact (substAll_sat (normalize F)).mp ((normalize_sat F).mp h)
  · intro h
    exact (normalize_sat F).mpr ((substAll_sat (normalize F)).mpr h)

/-- Total number of literal occurrences; the loop measure. -/
def totalLits : CNF → Nat
  | [] => 0
  | c :: cs => c.length + totalLits cs

/-- Does one more round make the formula smaller? -/
def improves (F : CNF) : Bool := decide (totalLits (step F) < totalLits F)

/-- Iterate `step` while the formula keeps getting smaller. -/
def loop : Nat → CNF → CNF
  | 0, F => F
  | n + 1, F =>
      match improves F with
      | true => loop n (step F)
      | false => step F

/-- Strong reduction: run to the fixed point of `step`. -/
def strongReduce (F : CNF) : CNF := loop (totalLits F + 1) F

theorem loop_sat (n : Nat) (F : CNF) : Satisfiable F ↔ Satisfiable (loop n F) := by
  induction n generalizing F with
  | zero => exact Iff.rfl
  | succ k ih =>
      cases h : improves F with
      | true =>
          simp only [loop, h]
          exact (step_sat F).trans (ih (step F))
      | false =>
          simp only [loop, h]
          exact step_sat F

/-- Satisfiability is preserved by the strong reduction. -/
theorem strongReduce_sat (F : CNF) : Satisfiable F ↔ Satisfiable (strongReduce F) :=
  loop_sat _ F

theorem strongReduce_sound (F : CNF) : Satisfiable F → Satisfiable (strongReduce F) :=
  fun h => (strongReduce_sat F).mp h

theorem strongReduce_complete (F : CNF) : Satisfiable (strongReduce F) → Satisfiable F :=
  fun h => (strongReduce_sat F).mpr h

/-! ## 10. Free variables of the reduced formula -/

def clauseVars : Clause → List Nat
  | [] => []
  | l :: ls => l.var :: clauseVars ls

def insertVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs =>
      match decide (x = v) with
      | true => x :: xs
      | false => x :: insertVar v xs

def varsOf : CNF → List Nat
  | [] => []
  | c :: cs => (clauseVars c).foldl (fun acc v => insertVar v acc) (varsOf cs)

/-- Number of free variables remaining after the strong reduction. -/
def strongResidual (F : CNF) : Nat := (varsOf (strongReduce F)).length

/-! ## 11. Encoded size -/

def clauseBitLength (c : Clause) : Nat := c.length + 1

def formulaBitLength : CNF → Nat
  | [] => 0
  | c :: cs => clauseBitLength c + formulaBitLength cs

theorem formulaBitLength_append (x y : CNF) :
    formulaBitLength (x ++ y) = formulaBitLength x + formulaBitLength y := by
  induction x with
  | nil => simp [formulaBitLength]
  | cons c cs ih =>
      rw [List.cons_append, formulaBitLength, formulaBitLength, ih, Nat.add_assoc]

theorem dedup_length_le (c : Clause) : (dedup c).length ≤ c.length := by
  induction c with
  | nil => simp [dedup]
  | cons l ls ih =>
      cases hm : memLit l ls with
      | true =>
          simp only [dedup, hm, List.length_cons]
          omega
      | false =>
          simp only [dedup, hm, List.length_cons]
          omega

theorem removeLit_length_le (l : Lit) (c : Clause) :
    (removeLit l c).length ≤ c.length := by
  induction c with
  | nil => simp [removeLit]
  | cons x xs ih =>
      cases hd : decide (x = l) with
      | true =>
          simp only [removeLit, hd, List.length_cons]
          omega
      | false =>
          simp only [removeLit, hd, List.length_cons]
          omega

theorem formulaBitLength_normalize_le (F : CNF) :
    formulaBitLength (normalize F) ≤ formulaBitLength F := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
      cases ht : isTaut c with
      | true =>
          simp only [normalize, ht, formulaBitLength]
          simp only [clauseBitLength]
          omega
      | false =>
          simp only [normalize, ht, formulaBitLength]
          simp only [clauseBitLength]
          have hd := dedup_length_le c
          omega

theorem formulaBitLength_subst_le (l : Lit) (F : CNF) :
    formulaBitLength (substFormula l F) ≤ formulaBitLength F := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
      simp only [substFormula, formulaBitLength, clauseBitLength]
      have hr := removeLit_length_le (Lit.flip l) c
      omega

theorem formulaBitLength_substAllAux_le (us : List Lit) (F : CNF) :
    formulaBitLength (substAllAux us F) ≤ formulaBitLength F := by
  induction us generalizing F with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
      exact Nat.le_trans (ih (substFormula l F)) (formulaBitLength_subst_le l F)

theorem formulaBitLength_step_le (F : CNF) :
    formulaBitLength (step F) ≤ formulaBitLength F :=
  Nat.le_trans (formulaBitLength_substAllAux_le (units (normalize F)) (normalize F))
    (formulaBitLength_normalize_le F)

theorem formulaBitLength_loop_le (n : Nat) (F : CNF) :
    formulaBitLength (loop n F) ≤ formulaBitLength F := by
  induction n generalizing F with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      cases h : improves F with
      | true =>
          simp only [loop, h]
          exact Nat.le_trans (ih (step F)) (formulaBitLength_step_le F)
      | false =>
          simp only [loop, h]
          exact formulaBitLength_step_le F

/-- The reduced formula is never longer than the original one. -/
theorem formulaBitLength_strongReduce_le (F : CNF) :
    formulaBitLength (strongReduce F) ≤ formulaBitLength F :=
  formulaBitLength_loop_le _ F

/-! ## 12. The runtime bound -/

/-- `C * (len + 1)^d + A * 2^k`, the cost of a polynomial pre-processing pass
    followed by a search over `k` residual free variables. -/
def runtimeBound (C A d len k : Nat) : Nat := C * (len + 1) ^ d + A * 2 ^ k

theorem pow_le_pow_base {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl _
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_le_pow_base h k) h

theorem one_le_pow {a : Nat} (h : 1 ≤ a) (k : Nat) : 1 ≤ a ^ k := by
  have h1 : 1 ^ k ≤ a ^ k := pow_le_pow_base h k
  rwa [Nat.one_pow] at h1

theorem le_pow_succ_self {a : Nat} (h : 1 ≤ a) : ∀ k : Nat, a ≤ a ^ (k + 1)
  | 0 => by rw [Nat.pow_one] <;> exact Nat.le_refl a
  | k + 1 => by
      have ih := le_pow_succ_self h k
      have hstep : a ^ (k + 1) ≤ a ^ (k + 1) * a := by
        calc a ^ (k + 1) = a ^ (k + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ a ^ (k + 1) * a := Nat.mul_le_mul_left _ h
      have hstep2 : a ^ (k + 1) * a = a ^ (k + 1 + 1) := (Nat.pow_succ _ _).symm
      have hstep3 : a ^ (k + 1) ≤ a ^ (k + 1 + 1) := by rw [← hstep2]; exact hstep
      exact Nat.le_trans ih hstep3

/-- If `k` is at most the binary logarithm, then `2^k` is at most the input. -/
theorem pow_two_le_of_le_log2 {m k : Nat} (hm : m ≠ 0) (h : k ≤ Nat.log2 m) :
    2 ^ k ≤ m :=
  (Nat.le_log2 hm).mp h

/--
  **Conditional polynomial theorem.**
  Assume the strong reduction leaves at most `log2 (n + 2)` free variables
  (`h_bound`) and that the encoded size of the reduced formula is bounded by
  `(n + 1)^d` (`h_size`).  Then the full runtime bound is bounded by a single
  monomial in the input size `n`.
-/
theorem conditional_polynomial (n : Nat) (F : CNF) (C A d : Nat)
    (h_bound : strongResidual F ≤ Nat.log2 (n + 2))
    (h_size : formulaBitLength (strongReduce F) ≤ (n + 1) ^ d) :
    ∃ (c : Nat) (deg : Nat),
      runtimeBound C A d (formulaBitLength (strongReduce F)) (strongResidual F)
        ≤ c * (n + 1) ^ deg := by
  have hm : n + 2 ≠ 0 := by omega
  have h2k : 2 ^ strongResidual F ≤ n + 2 := pow_two_le_of_le_log2 hm h_bound
  have hB : 1 ≤ n + 1 := by omega
  have hBd : 1 ≤ (n + 1) ^ d := one_le_pow hB d
  have hlen : formulaBitLength (strongReduce F) + 1 ≤ 2 * (n + 1) ^ d := by omega
  have h1a : (formulaBitLength (strongReduce F) + 1) ^ d
      ≤ 2 ^ d * ((n + 1) ^ d) ^ d := by
    have h := pow_le_pow_base hlen d
    rwa [Nat.mul_pow] at h
  have h1 : (formulaBitLength (strongReduce F) + 1) ^ d
      ≤ 2 ^ d * (n + 1) ^ (d * d) := by
    have e : ((n + 1) ^ d) ^ d = (n + 1) ^ (d * d) := (Nat.pow_mul (n + 1) d d).symm
    rw [← e]
    exact h1a
  have h2 : C * (formulaBitLength (strongReduce F) + 1) ^ d
      ≤ C * (2 ^ d * (n + 1) ^ (d * d)) :=
    Nat.mul_le_mul_left C h1
  have h3 : A * 2 ^ strongResidual F ≤ 2 * A * (n + 1) := by
    have hA1 : A * 2 ^ strongResidual F ≤ A * (n + 2) := Nat.mul_le_mul_left A h2k
    have hA2 : A * (n + 2) ≤ A * (2 * (n + 1)) :=
      Nat.mul_le_mul_left A (by omega)
    have hA3 : A * (2 * (n + 1)) = 2 * A * (n + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm A 2]
    calc A * 2 ^ strongResidual F ≤ A * (n + 2) := hA1
      _ ≤ A * (2 * (n + 1)) := hA2
      _ = 2 * A * (n + 1) := hA3
  have h4 : C * (2 ^ d * (n + 1) ^ (d * d))
      ≤ (C * 2 ^ d) * (n + 1) ^ (d * d + 1) := by
    have hXB : (n + 1) ^ (d * d) ≤ (n + 1) ^ (d * d) * (n + 1) := by
      calc (n + 1) ^ (d * d) = (n + 1) ^ (d * d) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 1) ^ (d * d) * (n + 1) := Nat.mul_le_mul_left _ hB
    calc C * (2 ^ d * (n + 1) ^ (d * d))
        = (C * 2 ^ d) * (n + 1) ^ (d * d) := by rw [Nat.mul_assoc]
      _ ≤ (C * 2 ^ d) * ((n + 1) ^ (d * d) * (n + 1)) :=
          Nat.mul_le_mul_left _ hXB
      _ = (C * 2 ^ d) * (n + 1) ^ (d * d + 1) := by rw [Nat.pow_succ]
  have h5 : 2 * A * (n + 1) ≤ (2 * A) * (n + 1) ^ (d * d + 1) := by
    have hBle : n + 1 ≤ (n + 1) ^ (d * d + 1) := le_pow_succ_self hB (d * d)
    exact Nat.mul_le_mul_left (2 * A) hBle
  refine ⟨C * 2 ^ d + 2 * A, d * d + 1, ?_⟩
  calc runtimeBound C A d (formulaBitLength (strongReduce F)) (strongResidual F)
      = C * (formulaBitLength (strongReduce F) + 1) ^ d + A * 2 ^ strongResidual F :=
        rfl
    _ ≤ C * (2 ^ d * (n + 1) ^ (d * d)) + (2 * A) * (n + 1) :=
        Nat.add_le_add h2 h3
    _ ≤ (C * 2 ^ d) * (n + 1) ^ (d * d + 1)
          + (2 * A) * (n + 1) ^ (d * d + 1) := Nat.add_le_add h4 h5
    _ = (C * 2 ^ d + 2 * A) * (n + 1) ^ (d * d + 1) := by rw [Nat.add_mul]

/-! ## 13. Concrete examples -/

/-- A tautology `(x ∨ ¬x)` and a duplicated literal. -/
def example1 : CNF := [[Lit.pos 0, Lit.neg 0], [Lit.pos 1, Lit.pos 1]]

/-- Unit propagation: `x`, `¬x ∨ y`, `¬y ∨ ¬y`. -/
def example2 : CNF := [[Lit.pos 0], [Lit.neg 0, Lit.pos 1], [Lit.neg 1, Lit.neg 1]]

/-- A satisfiable formula with a unit clause. -/
def example3 : CNF := [[Lit.pos 0, Lit.pos 1], [Lit.neg 1]]


/-! ## 14. Axiom check -/


/-! ## 15. Empty clauses -/

/-- A formula made of `n` empty clauses. -/
def empties : Nat → CNF
  | 0 => []
  | n + 1 => [] :: empties n

theorem totalLits_empties (n : Nat) : totalLits (empties n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, totalLits, ih]

theorem formulaBitLength_empties (n : Nat) : formulaBitLength (empties n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show 1 + formulaBitLength (empties k) = k + 1
      rw [ih]
      omega

theorem varsOf_empties (n : Nat) : varsOf (empties n) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, varsOf, clauseVars, ih]

theorem normalize_empties (n : Nat) : normalize (empties n) = empties n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, normalize, isTaut, dedup, ih]

theorem units_empties (n : Nat) : units (empties n) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, units, unitOf, ih]

theorem substFormula_empties (l : Lit) (n : Nat) : substFormula l (empties n) = empties n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, substFormula, removeLit, ih]

theorem step_empties (n : Nat) : step (empties n) = empties n := by
  simp [step, substAll, normalize_empties, units_empties, substAllAux]

theorem improves_empties (n : Nat) : improves (empties n) = false := by
  simp [improves, step_empties, totalLits_empties]

theorem loop_empties (j n : Nat) : loop j (empties n) = empties n := by
  induction j with
  | zero => rfl
  | succ k ih => simp [loop, improves_empties, step_empties]

theorem empties_append_empties (a b : Nat) : empties a ++ empties b = empties (a + b) := by
  induction a with
  | zero => simp [empties]
  | succ k ih => simp [empties, ih, Nat.succ_add]

/-! ## 16. Append lemmas and inert empty prefixes -/

theorem totalLits_append (x y : CNF) : totalLits (x ++ y) = totalLits x + totalLits y := by
  induction x with
  | nil => simp [totalLits]
  | cons c cs ih => simp [totalLits, ih, Nat.add_assoc]

theorem units_append (x y : CNF) : units (x ++ y) = units x ++ units y := by
  induction x with
  | nil => simp [units]
  | cons c cs ih => simp [units, ih, List.append_assoc]

theorem normalize_append (x y : CNF) : normalize (x ++ y) = normalize x ++ normalize y := by
  induction x with
  | nil => simp [normalize]
  | cons c cs ih =>
      cases ht : isTaut c with
      | true => simp [normalize, ht, ih]
      | false => simp [normalize, ht, ih]

theorem substFormula_append (l : Lit) (x y : CNF) :
    substFormula l (x ++ y) = substFormula l x ++ substFormula l y := by
  induction x with
  | nil => simp [substFormula]
  | cons c cs ih => simp [substFormula, ih]

theorem substAllAux_append (us : List Lit) (x y : CNF) :
    substAllAux us (x ++ y) = substAllAux us x ++ substAllAux us y := by
  induction us generalizing x y with
  | nil => simp [substAllAux]
  | cons l ls ih =>
      simp only [substAllAux, substFormula_append]
      exact ih (substFormula l x) (substFormula l y)

theorem substAllAux_empties (us : List Lit) (k : Nat) : substAllAux us (empties k) = empties k := by
  induction us with
  | nil => rfl
  | cons l ls ih => simp [substAllAux, substFormula_empties, ih]

theorem normalize_empties_append (k : Nat) (x : CNF) :
    normalize (empties k ++ x) = empties k ++ normalize x := by
  rw [normalize_append, normalize_empties]

theorem units_empties_append (k : Nat) (x : CNF) : units (empties k ++ x) = units x := by
  rw [units_append, units_empties, List.nil_append]

theorem totalLits_empties_append (k : Nat) (x : CNF) :
    totalLits (empties k ++ x) = totalLits x := by
  rw [totalLits_append, totalLits_empties, Nat.zero_add]

theorem substFormula_empties_append (l : Lit) (k : Nat) (x : CNF) :
    substFormula l (empties k ++ x) = empties k ++ substFormula l x := by
  rw [substFormula_append, substFormula_empties]

theorem substAllAux_empties_append (us : List Lit) (k : Nat) (x : CNF) :
    substAllAux us (empties k ++ x) = empties k ++ substAllAux us x := by
  rw [substAllAux_append, substAllAux_empties]

theorem step_empties_append (k : Nat) (x : CNF) : step (empties k ++ x) = empties k ++ step x := by
  simp only [step, normalize_empties_append, units_empties_append, substAll,
    substAllAux_empties_append]

theorem improves_empties_append (k : Nat) (x : CNF) : improves (empties k ++ x) = improves x := by
  simp [improves, step_empties_append, totalLits_empties_append]

theorem loop_empties_prefix (t : Nat) : ∀ (k : Nat) (x : CNF),
    loop t (empties k ++ x) = empties k ++ loop t x := by
  induction t with
  | zero => intro k x; rfl
  | succ j ih =>
      intro k x
      cases hv : improves x with
      | true => simp [loop, improves_empties_append, hv, step_empties_append, ih]
      | false => simp [loop, improves_empties_append, hv, step_empties_append]

/-! ## 17. Small arithmetic and literal facts -/

theorem decide_true_of {p : Prop} [Decidable p] (h : p) : decide p = true := by
  cases hd : decide p with
  | false => exact absurd h (of_decide_eq_false hd)
  | true => rfl

theorem decide_false_of_not {p : Prop} [Decidable p] (h : ¬p) : decide p = false := by
  cases hd : decide p with
  | false => rfl
  | true => exact absurd (of_decide_eq_true hd) h

theorem pos_succ_ne_self (r : Nat) : Lit.pos (r + 1) ≠ Lit.pos r := by
  intro h
  have h2 : (Lit.pos (r + 1)).var = (Lit.pos r).var := congrArg Lit.var h
  simp [Lit.var] at h2

theorem neg_succ_ne_self (r : Nat) : Lit.neg (r + 1) ≠ Lit.neg r := by
  intro h
  have h2 : (Lit.neg (r + 1)).var = (Lit.neg r).var := congrArg Lit.var h
  simp [Lit.var] at h2

theorem decide_pos_succ_ne_self (r : Nat) :
    decide (Lit.pos (r + 1) = Lit.pos r) = false :=
  decide_false_of_not (pos_succ_ne_self r)

theorem decide_neg_succ_ne_self (r : Nat) :
    decide (Lit.neg (r + 1) = Lit.neg r) = false :=
  decide_false_of_not (neg_succ_ne_self r)

theorem pow_le_pow_of_le_exp {a : Nat} (ha : 1 ≤ a) {k n : Nat} (h : k ≤ n) : a ^ k ≤ a ^ n := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      exact Nat.le_refl _
  | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · have hkm : k ≤ m := by omega
        have h1 : a ^ k ≤ a ^ m := ih hkm
        have h2 : a ^ m ≤ a ^ (m + 1) := by
          rw [Nat.pow_succ]
          calc a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
            _ ≤ a ^ m * a := Nat.mul_le_mul_left _ ha
        exact Nat.le_trans h1 h2
      · have hk : k = m + 1 := by omega
        subst hk
        exact Nat.le_refl _

/-! ## 18. The unit-propagation ladder -/

/-- The links of the ladder: link `r` is the pair of clauses
    `(¬x_r ∨ x_{r+1})`, `(¬x_r ∨ ¬x_{r+1})`. -/
def chainTail : Nat → Nat → CNF
  | _, 0 => []
  | r, m + 1 =>
      [Lit.neg r, Lit.pos (r + 1)] :: [Lit.neg r, Lit.neg (r + 1)] :: chainTail (r + 1) m

/-- A state of the ladder reduction: the two live units of variable `r`
    followed by `m` links still to be consumed. -/
def ladder (r m : Nat) : CNF := [Lit.pos r] :: [Lit.neg r] :: chainTail r m

theorem totalLits_chainTail (r m : Nat) : totalLits (chainTail r m) = 4 * m := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih =>
      have h : totalLits (chainTail (r + 1) k) = 4 * k := ih (r + 1)
      show 2 + (2 + totalLits (chainTail (r + 1) k)) = 4 * (k + 1)
      rw [h]
      omega

theorem totalLits_ladder (r m : Nat) : totalLits (ladder r m) = 4 * m + 2 := by
  have h : totalLits (chainTail r m) = 4 * m := totalLits_chainTail r m
  show 1 + (1 + totalLits (chainTail r m)) = 4 * m + 2
  rw [h]
  omega

theorem isTaut_link_pos (r : Nat) : isTaut [Lit.neg r, Lit.pos (r + 1)] = false := by
  simp [isTaut, hasFlip, Lit.flip]

theorem isTaut_link_neg (r : Nat) : isTaut [Lit.neg r, Lit.neg (r + 1)] = false := by
  simp [isTaut, hasFlip, Lit.flip]

theorem dedup_link_pos (r : Nat) :
    dedup [Lit.neg r, Lit.pos (r + 1)] = [Lit.neg r, Lit.pos (r + 1)] := by
  simp [dedup, memLit]

theorem dedup_link_neg (r : Nat) :
    dedup [Lit.neg r, Lit.neg (r + 1)] = [Lit.neg r, Lit.neg (r + 1)] := by
  simp [dedup, memLit]

theorem normalize_link (r : Nat) (rest : CNF) :
    normalize ([Lit.neg r, Lit.pos (r + 1)] :: [Lit.neg r, Lit.neg (r + 1)] :: rest)
      = [Lit.neg r, Lit.pos (r + 1)] :: [Lit.neg r, Lit.neg (r + 1)] :: normalize rest := by
  simp [normalize, isTaut_link_pos, isTaut_link_neg, dedup_link_pos, dedup_link_neg]

theorem normalize_chainTail (r m : Nat) : normalize (chainTail r m) = chainTail r m := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih => simp [chainTail, normalize_link, ih]

theorem normalize_unit_head (l : Lit) (rest : CNF) :
    normalize ([l] :: rest) = [l] :: normalize rest := by
  simp [normalize, isTaut, hasFlip, dedup, memLit]

theorem normalize_ladder (r m : Nat) : normalize (ladder r m) = ladder r m := by
  rw [ladder, normalize_unit_head, normalize_unit_head, normalize_chainTail]

theorem units_chainTail (r m : Nat) : units (chainTail r m) = [] := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih => simp [chainTail, units, unitOf, ih]

theorem units_ladder (r m : Nat) : units (ladder r m) = [Lit.pos r, Lit.neg r] := by
  rw [ladder]
  have h1 : units ([Lit.pos r] :: [Lit.neg r] :: chainTail r m)
      = unitOf [Lit.pos r] ++ (unitOf [Lit.neg r] ++ units (chainTail r m)) := rfl
  rw [h1, units_chainTail]
  rfl

theorem flip_var (l : Lit) : (Lit.flip l).var = l.var := by
  cases l <;> rfl

theorem removeLit_of_var_ne {l : Lit} {c : Clause}
    (h : ∀ x, MemLit x c → x.var ≠ l.var) : removeLit l c = c := by
  induction c with
  | nil => rfl
  | cons y ys ih =>
      have hy : y ≠ l := by
        intro hh
        exact h y (Or.inl rfl) (by rw [hh])
      have hd : decide (y = l) = false := decide_false_of_not hy
      simp only [removeLit, hd]
      rw [ih (fun x hx => h x (Or.inr hx))]

theorem substFormula_of_var_ne {l : Lit} {G : CNF}
    (h : ∀ c, MemC c G → ∀ x, MemLit x c → x.var ≠ l.var) : substFormula l G = G := by
  induction G with
  | nil => rfl
  | cons c cs ih =>
      have hc : removeLit (Lit.flip l) c = c := by
        apply removeLit_of_var_ne
        intro x hx
        rw [flip_var]
        exact h c (Or.inl rfl) x hx
      have hcs : substFormula l cs = cs := ih (fun d hd => h d (Or.inr hd))
      simp only [substFormula, hc, hcs]

theorem chainTail_var (s m : Nat) :
    ∀ (c : Clause), MemC c (chainTail s m) → ∀ x, MemLit x c → s ≤ x.var := by
  induction m generalizing s with
  | zero =>
      intro c hc
      simp [chainTail, MemC] at hc
  | succ k ih =>
      intro c hc x hx
      simp only [chainTail, MemC] at hc
      rcases hc with rfl | rfl | hc
      · simp only [MemLit, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.le_refl s
        · have hv : (Lit.pos (s + 1)).var = s + 1 := rfl
          rw [hv]
          omega
      · simp only [MemLit, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.le_refl s
        · have hv : (Lit.neg (s + 1)).var = s + 1 := rfl
          rw [hv]
          omega
      · have h2 : s + 1 ≤ x.var := ih (s + 1) c hc x hx
        omega

theorem substFormula_chainTail (l : Lit) (m : Nat) :
    substFormula l (chainTail (l.var + 1) m) = chainTail (l.var + 1) m := by
  apply substFormula_of_var_ne
  intro c hc x hx
  have h1 : l.var + 1 ≤ x.var := chainTail_var (l.var + 1) m c hc x hx
  omega

theorem substFormula_chainTail_pos (r m : Nat) :
    substFormula (Lit.pos r) (chainTail (r + 1) m) = chainTail (r + 1) m := by
  have h := substFormula_chainTail (Lit.pos r) m
  simpa [Lit.var] using h

theorem substFormula_chainTail_neg (r m : Nat) :
    substFormula (Lit.neg r) (chainTail (r + 1) m) = chainTail (r + 1) m := by
  have h := substFormula_chainTail (Lit.neg r) m
  simpa [Lit.var] using h

theorem removeLit_neg_pos (r : Nat) : removeLit (Lit.neg r) [Lit.pos r] = [Lit.pos r] := by
  simp [removeLit]

theorem removeLit_neg_neg (r : Nat) : removeLit (Lit.neg r) [Lit.neg r] = [] := by
  simp [removeLit]

theorem removeLit_neg_link_pos (r : Nat) :
    removeLit (Lit.neg r) [Lit.neg r, Lit.pos (r + 1)] = [Lit.pos (r + 1)] := by
  simp [removeLit]

theorem removeLit_neg_link_neg (r : Nat) :
    removeLit (Lit.neg r) [Lit.neg r, Lit.neg (r + 1)] = [Lit.neg (r + 1)] := by
  simp [removeLit]

theorem removeLit_pos_pos (r : Nat) : removeLit (Lit.pos r) [Lit.pos r] = [] := by
  simp [removeLit]

theorem removeLit_pos_pos_succ (r : Nat) :
    removeLit (Lit.pos r) [Lit.pos (r + 1)] = [Lit.pos (r + 1)] := by
  simp [removeLit]

theorem removeLit_pos_neg_succ (r : Nat) :
    removeLit (Lit.pos r) [Lit.neg (r + 1)] = [Lit.neg (r + 1)] := by
  simp [removeLit]

theorem subst_ladder_pos (r m : Nat) :
    substFormula (Lit.pos r) (ladder r (m + 1))
      = [Lit.pos r] :: [] :: [Lit.pos (r + 1)] :: [Lit.neg (r + 1)] :: chainTail (r + 1) m := by
  simp only [ladder, chainTail, substFormula, Lit.flip,
    removeLit_neg_pos, removeLit_neg_neg, removeLit_neg_link_pos, removeLit_neg_link_neg,
    substFormula_chainTail_pos]

theorem subst_ladder_neg (r m : Nat) :
    substFormula (Lit.neg r)
        ([Lit.pos r] :: [] :: [Lit.pos (r + 1)] :: [Lit.neg (r + 1)] :: chainTail (r + 1) m)
      = empties 2 ++ ladder (r + 1) m := by
  simp only [ladder, empties, substFormula, Lit.flip,
    removeLit_pos_pos, removeLit_pos_pos_succ, removeLit_pos_neg_succ,
    substFormula_chainTail_neg]
  rfl

theorem step_ladder_succ (r m : Nat) :
    step (ladder r (m + 1)) = empties 2 ++ ladder (r + 1) m := by
  have h1 : step (ladder r (m + 1))
      = substFormula (Lit.neg r) (substFormula (Lit.pos r) (ladder r (m + 1))) := by
    simp [step, substAll, normalize_ladder, units_ladder, substAllAux]
  rw [h1, subst_ladder_pos, subst_ladder_neg]

theorem subst_ladder_zero (r : Nat) :
    substFormula (Lit.pos r) (ladder r 0) = [[Lit.pos r], []] := by
  simp only [ladder, chainTail, substFormula, Lit.flip, removeLit_neg_pos, removeLit_neg_neg]

theorem subst_ladder_zero_neg (r : Nat) :
    substFormula (Lit.neg r) ([[Lit.pos r], []]) = empties 2 := by
  simp [substFormula, Lit.flip, removeLit, empties]

theorem step_ladder_zero (r : Nat) : step (ladder r 0) = empties 2 := by
  have h1 : step (ladder r 0)
      = substFormula (Lit.neg r) (substFormula (Lit.pos r) (ladder r 0)) := by
    simp [step, substAll, normalize_ladder, units_ladder, substAllAux]
  rw [h1, subst_ladder_zero, subst_ladder_zero_neg]

theorem improves_ladder_succ (r m : Nat) : improves (ladder r (m + 1)) = true := by
  have h1 : totalLits (step (ladder r (m + 1))) = 4 * m + 2 := by
    rw [step_ladder_succ, totalLits_empties_append, totalLits_ladder]
  rw [improves, h1, totalLits_ladder]
  rw [decide_true_of (by omega : 4 * m + 2 < 4 * (m + 1) + 2)]

theorem improves_ladder_zero (r : Nat) : improves (ladder r 0) = true := by
  have h1 : totalLits (step (ladder r 0)) = 0 := by
    rw [step_ladder_zero, totalLits_empties]
  rw [improves, h1, totalLits_ladder]
  rw [decide_true_of (by omega : 0 < 4 * 0 + 2)]

theorem loop_of_improves (t : Nat) (X : CNF) (h : improves X = true) :
    loop (Nat.succ t) X = loop t (step X) := by
  simp [loop, h]

theorem loop_ladder (m r j : Nat) :
    loop (Nat.succ (m + j)) (ladder r m) = empties (2 * m + 2) := by
  induction m generalizing r j with
  | zero =>
      rw [Nat.zero_add]
      rw [loop_of_improves j (ladder r 0) (improves_ladder_zero r)]
      rw [step_ladder_zero]
      exact loop_empties j 2
  | succ m ih =>
      rw [show Nat.succ ((m + 1) + j) = Nat.succ (Nat.succ (m + j)) from by omega]
      rw [loop_of_improves (Nat.succ (m + j)) (ladder r (m + 1)) (improves_ladder_succ r m)]
      rw [step_ladder_succ]
      rw [loop_empties_prefix]
      rw [ih (r + 1) j]
      rw [empties_append_empties]
      congr 1
      omega

theorem strongReduce_ladder (K : Nat) : strongReduce (ladder 0 K) = empties (2 * K + 2) := by
  show loop (totalLits (ladder 0 K) + 1) (ladder 0 K) = empties (2 * K + 2)
  rw [totalLits_ladder]
  rw [show 4 * K + 2 + 1 = Nat.succ (K + (3 * K + 2)) from by omega]
  exact loop_ladder K 0 (3 * K + 2)

theorem strongReduce_nil : strongReduce ([] : CNF) = [] := by decide

/-- The ladder family: `unitChainCNF n` is a refutation ladder on the variables
    `0, …, n` that unit propagation collapses completely. -/
def unitChainCNF : Nat → CNF
  | 0 => []
  | n + 1 => ladder 0 (n + 1)

theorem strongReduce_unitChain_succ (n : Nat) :
    strongReduce (unitChainCNF (n + 1)) = empties (2 * (n + 1) + 2) := by
  rw [unitChainCNF, strongReduce_ladder]

theorem strongReduce_unitChain_zero : strongReduce (unitChainCNF 0) = [] := by
  show strongReduce ([] : CNF) = []
  exact strongReduce_nil

theorem unitChain_residual_eq (n : Nat) : strongResidual (unitChainCNF n) = 0 := by
  cases n with
  | zero =>
      have h : strongReduce (unitChainCNF 0) = ([] : CNF) := strongReduce_unitChain_zero
      simp [strongResidual, h, varsOf]
  | succ k =>
      have h : strongReduce (unitChainCNF (k + 1)) = empties (2 * (k + 1) + 2) :=
        strongReduce_unitChain_succ k
      simp [strongResidual, h, varsOf_empties]

theorem unitChain_residual_le (n : Nat) :
    strongResidual (unitChainCNF n) ≤ Nat.log2 (n + 2) := by
  rw [unitChain_residual_eq n]
  exact Nat.zero_le _

theorem unitChain_size_le (n : Nat) :
    formulaBitLength (strongReduce (unitChainCNF n)) ≤ (n + 1) ^ 2 := by
  cases n with
  | zero =>
      have h : strongReduce (unitChainCNF 0) = ([] : CNF) := strongReduce_unitChain_zero
      rw [h]
      simp [formulaBitLength]
  | succ k =>
      have h : strongReduce (unitChainCNF (k + 1)) = empties (2 * (k + 1) + 2) :=
        strongReduce_unitChain_succ k
      rw [h, formulaBitLength_empties]
      show 2 * (k + 1) + 2 ≤ (k + 2) ^ 2
      have h1 : 2 * (k + 1) + 2 ≤ 2 * (k + 2) := by omega
      have h2 : 2 * (k + 2) ≤ (k + 2) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_le_mul_right (k + 2) (by omega : 2 ≤ k + 2)
      exact Nat.le_trans h1 h2

/--
  **Unconditional polynomial theorem for the ladder family.**
  No hypothesis at all: the residual-variable bound and the size bound are
  proved outright for `unitChainCNF n`, so `conditional_polynomial` closes.
-/
theorem unitChain_unconditional_poly (n C A d : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A d
          (formulaBitLength (strongReduce (unitChainCNF n)))
          (strongResidual (unitChainCNF n))
        ≤ c * (n + 1) ^ deg := by
  have hB : 1 ≤ formulaBitLength (strongReduce (unitChainCNF n)) + 1 := by omega
  have hmono :
      runtimeBound C A d (formulaBitLength (strongReduce (unitChainCNF n)))
          (strongResidual (unitChainCNF n))
        ≤ runtimeBound C A (max d 2) (formulaBitLength (strongReduce (unitChainCNF n)))
          (strongResidual (unitChainCNF n)) := by
    show C * (formulaBitLength (strongReduce (unitChainCNF n)) + 1) ^ d
          + A * 2 ^ strongResidual (unitChainCNF n)
        ≤ C * (formulaBitLength (strongReduce (unitChainCNF n)) + 1) ^ (max d 2)
          + A * 2 ^ strongResidual (unitChainCNF n)
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left C (pow_le_pow_of_le_exp hB (Nat.le_max_left d 2))) _
  have hsize : formulaBitLength (strongReduce (unitChainCNF n)) ≤ (n + 1) ^ (max d 2) := by
    have h1 : formulaBitLength (strongReduce (unitChainCNF n)) ≤ (n + 1) ^ 2 :=
      unitChain_size_le n
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (max d 2) :=
      pow_le_pow_of_le_exp (by omega : 1 ≤ n + 1) (Nat.le_max_right d 2)
    exact Nat.le_trans h1 h2
  obtain ⟨c, deg, hc⟩ := conditional_polynomial n (unitChainCNF n) C A (max d 2)
    (unitChain_residual_le n) hsize
  exact ⟨c, deg, Nat.le_trans hmono hc⟩

/-! ## 19. Concrete instances, with no hypotheses at all -/

theorem example1_residual_bound : strongResidual example1 ≤ Nat.log2 (1 + 2) := by decide

theorem example1_size_bound : formulaBitLength (strongReduce example1) ≤ (1 + 1) ^ 1 := by decide

theorem example1_poly (C A : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A 1 (formulaBitLength (strongReduce example1)) (strongResidual example1)
        ≤ c * (1 + 1) ^ deg :=
  conditional_polynomial 1 example1 C A 1 example1_residual_bound example1_size_bound

theorem example2_residual_bound : strongResidual example2 ≤ Nat.log2 (2 + 2) := by decide

theorem example2_size_bound : formulaBitLength (strongReduce example2) ≤ (2 + 1) ^ 2 := by decide

theorem example2_poly (C A : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A 2 (formulaBitLength (strongReduce example2)) (strongResidual example2)
        ≤ c * (2 + 1) ^ deg :=
  conditional_polynomial 2 example2 C A 2 example2_residual_bound example2_size_bound

theorem example3_residual_bound : strongResidual example3 ≤ Nat.log2 (2 + 2) := by decide

theorem example3_size_bound : formulaBitLength (strongReduce example3) ≤ (2 + 1) ^ 2 := by decide

theorem example3_poly (C A : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A 2 (formulaBitLength (strongReduce example3)) (strongResidual example3)
        ≤ c * (2 + 1) ^ deg :=
  conditional_polynomial 2 example3 C A 2 example3_residual_bound example3_size_bound

/-! ## 20. Axiom audit -/


end StrongReduction


namespace StructuralPNP

/-- Exact uncompressed inclusion-exclusion recurrence. The Python implementation
compresses equal terms; this is its finite-set reference model. -/
def connectedRemaining {A : Type} [DecidableEq A] (U : Finset A) :
    List (Finset A) → Finset A
  | [] => U
  | B :: bs => connectedRemaining U bs \ B

def connectedOverlapCount {A : Type} [DecidableEq A] (U : Finset A) :
    List (Finset A) → Nat
  | [] => U.card
  | B :: bs => connectedOverlapCount U bs -
      connectedOverlapCount (U ∩ B) bs

theorem connected_remaining_inter {A : Type} [DecidableEq A]
    (U B : Finset A) (bs : List (Finset A)) :
    connectedRemaining (U ∩ B) bs = connectedRemaining U bs ∩ B := by
  induction bs with
  | nil => rfl
  | cons C bs ih =>
    simp only [connectedRemaining, ih]
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto

theorem connected_overlap_count_exact {A : Type} [DecidableEq A]
    (bs : List (Finset A)) (U : Finset A) :
    connectedOverlapCount U bs = (connectedRemaining U bs).card := by
  induction bs generalizing U with
  | nil => rfl
  | cons B bs ih =>
    simp only [connectedOverlapCount, connectedRemaining, ih,
      connected_remaining_inter]
    let S := connectedRemaining U bs
    have hu : (S \ B) ∪ (S ∩ B) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hi : (S \ B) ∩ (S ∩ B) = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
      tauto
    have h := Finset.card_union_add_card_inter (S \ B) (S ∩ B)
    rw [hu, hi, Finset.card_empty, Nat.add_zero] at h
    change S.card - (S ∩ B).card = (S \ B).card
    omega

noncomputable def connectedRegionCount {n : Nat} (F : PriorFiniteCNF n) : Nat := by
  classical
  exact connectedOverlapCount Finset.univ (F.map forbiddenVertices)

theorem connected_region_count_exact {n : Nat} (F : PriorFiniteCNF n) :
    connectedRegionCount F = priorFiniteCount F := by
  classical
  unfold connectedRegionCount priorFiniteCount
  rw [connected_overlap_count_exact]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  induction F with
  | nil => simp [connectedRemaining, priorFiniteEval]
  | cons C F ih =>
    simp only [List.map_cons, connectedRemaining, Finset.mem_sdiff, ih,
      forbidden_vertex_exact, not_not]
    change priorFiniteEval F a = true ∧ clauseHolds a C ↔
      (C.any (fun l => a l.1 == l.2) && priorFiniteEval F a) = true
    simp [clauseHolds, and_comm]

/-- Choose the clause-based recurrence or the assignment-count reference.
The optimized Python dictionary and traversal are not defined by this model. -/
noncomputable def connectedHybridCount {n : Nat} (F : PriorFiniteCNF n) : Nat :=
  if F.length ≤ n then connectedRegionCount F else priorFiniteCount F

theorem connected_hybrid_count_exact {n : Nat} (F : PriorFiniteCNF n) :
    connectedHybridCount F = priorFiniteCount F := by
  unfold connectedHybridCount
  split
  · exact connected_region_count_exact F
  · rfl

theorem connected_hybrid_decision_exact {n : Nat} (F : PriorFiniteCNF n) :
    0 < connectedHybridCount F ↔ geoFeasible (priorNatCNF F) := by
  rw [connected_hybrid_count_exact, prior_finite_count_pos, geo_cnf_iff]

/-- Disjoint components and unconstrained variables multiply the exact count. -/
theorem connected_independent_free_count {A B : Type} [Finite A] [Finite B]
    (P : A → Prop) (Q : B → Prop) (f : Nat) :
    Nat.card {z : (A × B) × (Fin f → Bool) // P z.1.1 ∧ Q z.1.2} =
      Nat.card {a : A // P a} * Nat.card {b : B // Q b} * 2^f := by
  rw [free_block_count (fun z : A × B => P z.1 ∧ Q z.2) f,
    independent_count P Q]

end StructuralPNP

namespace ConnectedReduction
open StructuralPNP

def encodeLit (l : StrongReduction.Lit) : Nat × Bool :=
  (l.var, l.pol)

def encodeCNF (F : StrongReduction.CNF) : List (RClause Nat) :=
  F.map (fun c => c.map encodeLit)

theorem encoded_clause_exact (a : Nat → Bool) (C : StrongReduction.Clause) :
    StrongReduction.evalClause a C = true ↔ clauseHolds a (C.map encodeLit) := by
  induction C with
  | nil => simp [StrongReduction.evalClause, clauseHolds]
  | cons l C ih =>
    rw [StrongReduction.evalClause, StrongReduction.or_eq_true, ih]
    change (l.eval a = true ∨ clauseHolds a (C.map encodeLit)) ↔
      clauseHolds a ([encodeLit l] ++ C.map encodeLit)
    rw [clause_append_iff]
    have hl : l.eval a = true ↔ clauseHolds a [encodeLit l] := by
      cases l <;> simp [StrongReduction.Lit.eval, StrongReduction.Lit.var,
        StrongReduction.Lit.pol, encodeLit, clauseHolds]
    rw [hl]

theorem encoded_cnf_exact (a : Nat → Bool) (F : StrongReduction.CNF) :
    StrongReduction.evalFormula a F = true ↔ cnfHolds a (encodeCNF F) := by
  induction F with
  | nil => simp [StrongReduction.evalFormula, encodeCNF, cnfHolds]
  | cons C F ih =>
    rw [StrongReduction.evalFormula, StrongReduction.and_eq_true, encoded_clause_exact, ih]
    change (clauseHolds a (C.map encodeLit) ∧ cnfHolds a (encodeCNF F)) ↔
      cnfHolds a (C.map encodeLit :: encodeCNF F)
    constructor
    · rintro ⟨hc,hF⟩ d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact hc
      · exact hF d h
    · intro h
      exact ⟨h _ (by simp), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

/-- The original strong reduction is reused without modifying its source.
The reduced exact-count predicate is transported to the original formula. -/
theorem connected_reduced_count_decision (F : StrongReduction.CNF) :
    (0 < count (dpVariables (encodeCNF (StrongReduction.strongReduce F))).length
      (cnfWord (encodeCNF (StrongReduction.strongReduce F)))) ↔
        StrongReduction.Satisfiable F := by
  rw [cnf_word_count_pos, StrongReduction.strongReduce_sat F]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(encoded_cnf_exact a _).mpr ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(encoded_cnf_exact a _).mp ha⟩

end ConnectedReduction


namespace ConnectedReduction
open ComplexityTheory StructuralPNP IntegratedResearch

/-- The finite residual count after the original strong reduction. -/
def connectedReducedCount (F : StrongReduction.CNF) : Nat :=
  let G := encodeCNF (StrongReduction.strongReduce F)
  count (dpVariables G).length (cnfWord G)

theorem connected_reduced_exact (F : StrongReduction.CNF) :
    0 < connectedReducedCount F ↔ StrongReduction.Satisfiable F :=
  connected_reduced_count_decision F

/-- Explicit remaining machine-level obligation. The decision machine is
uniform in its input, and its correctness is required for every input.
This is a proposition to prove, not an assumed global theorem. -/
def ConnectedUniformMachine : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ (encode : List Bool → StrongReduction.CNF) (D : List Bool → Bool),
      IsPolyTime D ∧
      (∀ x, StrongReduction.Satisfiable (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      (∀ x, D x = true ↔ 0 < connectedReducedCount (encode x))

theorem connected_uniform_positive (h : ConnectedUniformMachine) :
    PositiveA := by
  intro p R hR
  obtain ⟨encode,D,hD,hencode,hcount⟩ := h p R hR
  refine ⟨D,hD,?_⟩
  intro x
  exact (hcount x).trans ((connected_reduced_exact (encode x)).trans (hencode x))

theorem connected_uniform_equality (h : ConnectedUniformMachine) :
    P = NP :=
  positive_a_iff.mp (connected_uniform_positive h)

theorem connected_official_bridge (h : ConnectedUniformMachine) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  intro hne
  exact hne (connected_uniform_equality h)

/-- Necessity only: if equality holds, the decision itself can choose a
constant satisfiable or unsatisfiable CNF. This is not an independent
polynomial reduction or an implementation of the optimized Python solver. -/
theorem connected_uniform_of_equality (h : P = NP) :
    ConnectedUniformMachine := by
  intro p R hR
  obtain ⟨D,hD,hcorrect⟩ := (positive_a_iff.mpr h) p R hR
  let encode : List Bool → StrongReduction.CNF :=
    fun x => if D x then [] else [[]]
  have hy : StrongReduction.Satisfiable ([] : StrongReduction.CNF) :=
    ⟨fun _ => false, rfl⟩
  have hn : ¬ StrongReduction.Satisfiable ([[]] : StrongReduction.CNF) := by
    rintro ⟨a,ha⟩
    simp [StrongReduction.evalFormula, StrongReduction.evalClause] at ha
  have he (x : List Bool) :
      StrongReduction.Satisfiable (encode x) ↔ D x = true := by
    cases hd : D x <;> simp [encode,hd,hy,hn]
  exact ⟨encode,D,hD,fun x => (he x).trans (hcorrect x),
    fun x => (he x).symm.trans (connected_reduced_exact (encode x)).symm⟩

theorem connected_uniform_iff_official :
    ConnectedUniformMachine ↔ ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  constructor
  · exact connected_official_bridge
  · intro h
    apply connected_uniform_of_equality
    exact Classical.byContradiction h

end ConnectedReduction


/-!
  Left To Solve submission tail — P vs NP. kdurepo/math, branch research/p-vs-np.

  This file is the last segment of the verified artifact. `lefttosolve/sources.txt`
  lists the `research/` modules that are concatenated, in order, before this file;
  `lefttosolve/tools/check.sh` assembles and compiles that artifact against
  formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

  What it states
  --------------
  The official target `type_of% @ComplexityTheory.P_ne_NP` (i.e. `P ≠ NP`)
  is stated only in the two honest conditional forms that are actually proved,
  plus their disjunction. Nothing here asserts the target itself.

  What it does not state
  ----------------------
  `theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := ...`
  — the unconditional shape upstream `tools/lint.py` expects — is absent on
  purpose. P vs NP is open: such a declaration at this pin would only be
  closable with `sorry` or a custom `axiom`, and `tools/lint.py` rejects both.
  The gate therefore requires the conditional forms below and rejects the
  unconditional one.

  Boundary: `ProjectedUniformCertificate` is not proved. The theorems here
  say what follows *if* it (or the three positive conditions) holds.
-/

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

/-- Conditional disproof through the projected uniform certificate. -/
theorem conditional_disproof_projected_certificate :
    ProjectedUniformCertificate → ¬ (type_of% @ComplexityTheory.P_ne_NP) :=
  official_target_iff_certificate.mpr

/-- Conditional disproof through the three positive conditions. -/
theorem conditional_disproof_positive_conditions :
    (PositiveA ∧ PositiveB ∧ PositiveC) → ¬ (type_of% @ComplexityTheory.P_ne_NP) :=
  fun h => official_target_iff_certificate.mpr (positive_conditions_iff_certificate.mp h)

/-- Both premises at once, in one statement. -/
theorem conditional_disproof_summary :
    (ProjectedUniformCertificate ∨ (PositiveA ∧ PositiveB ∧ PositiveC)) →
      ¬ (type_of% @ComplexityTheory.P_ne_NP) :=
  fun h => h.elim conditional_disproof_projected_certificate
    conditional_disproof_positive_conditions

end IntegratedResearch
