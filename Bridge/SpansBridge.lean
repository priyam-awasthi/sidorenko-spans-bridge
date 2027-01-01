/- Copyright (c) 2026. Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Combinatorics.Sidorenko.Spans
import Sidorenko.ResidualBridge

/-!
# Bridge from `Sidorenko.placed_residual_constant_28` to `Spans.lean`'s `NonDirectPairProfile` count

This module connects the sequential rank/remainder bound proven in `Sidorenko.ResidualBridge`
(`R ≤ 28·d`, plus the offset refinements `R ≤ 28·d - 4` for `D ≥ 28` and `R ≤ 29·d - 12` for
`D ≥ 29`) directly to OpenAI's exact `NonDirectPairProfile` cardinality bound in
`OAI/Combinatorics/Sidorenko/Spans.lean`:

* `nondirectPairProfile_card_bound_of_residual_bound`: parametric bridge proving that for any
  constant `C : ℕ`, if every `basis : Sidorenko.Pair → Option (E × E)` satisfies `R ≤ C * d`,
  then for every `D : ℕ` and every `h : Fin 33 → ℕ` with `∀ e, h e = 0 ∨ h e = 2` supported on
  the 28 separation-1 pairs (`∀ e, separationCount e = 1 ∨ h e = 0`),
  ```
  (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
    2 ^ 28 * 65 ^ 56 * (lagrangianConstant D) ^ 13 *
      (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)
  ```
* `nondirectPairProfile_card_bound_28`: corollary at `C = 28` for all `D : ℕ` (down from `1575`).
* `nondirectPairProfile_card_bound_20_of_ge_28`: corollary at `C = 20` for all `D ≥ 28`,
  combining `R ≤ 28·d - 4` (`placed_nondirect_exponent_transfer_24`) with the exact
  `GL₂(𝔽_q)` basis normalization savings `-2·m ≤ -4` (since `¬ iSupIndep` forces `m ≥ 2`).
* `nondirectPairProfile_card_bound_13_of_ge_29`: corollary at `C = 13` for all `D ≥ 29`,
  combining `R ≤ 29·d - 12` (`placed_nondirect_exponent_transfer_29_17`) with `-2·m ≤ -4`.
* `residual_gain_bound_supported_{28,20,13}`: applies the `Tail.lean` gain `(2/3) * S` where
  `S = ∑ e, triangular (h e) ≤ 28 * 3 = 84` on separation-1 supported profiles, giving
  `-(D : ℝ) + 84`, `-(D : ℝ) + 76`, and `-(D : ℝ) + 69` (all far below OpenAI's `1641`).
-/

namespace SidorenkoSpansBridge

open Module Submodule
open scoped BigOperators
open OAI.SidorenkoCounterexample

/-! ## Section 1: Exact correspondence between `Sidorenko.allowed` and `pairVertices` -/

def pairToFinset (e : Sidorenko.Pair) : Finset (Fin 13) := {e.1, e.2}

/-- Maps each of the 28 separation-1 pairs in `Sidorenko.allowed` to its index in
`OAI.SidorenkoCounterexample.pairVertices : Fin 33 → Finset (Fin 13)`. -/
def pairIndex : Sidorenko.Pair → Fin 33
  | (1, 3) => 6
  | (1, 9) => 9
  | (3, 11) => 13
  | (1, 7) => 19
  | (1, 10) => 11
  | (1, 12) => 15
  | (3, 4) => 8
  | (3, 10) => 12
  | (4, 9) => 10
  | (4, 11) => 14
  | (6, 11) => 29
  | (8, 9) => 18
  | (8, 11) => 22
  | (9, 12) => 16
  | (10, 11) => 21
  | (0, 9) => 3
  | (0, 3) => 1
  | (5, 11) => 27
  | (2, 9) => 4
  | (0, 1) => 5
  | (2, 3) => 2
  | (7, 10) => 20
  | (2, 4) => 7
  | (8, 12) => 24
  | (6, 12) => 31
  | (6, 8) => 28
  | (6, 7) => 30
  | (5, 7) => 25
  | _ => 0

theorem pairIndex_spec : ∀ e ∈ Sidorenko.allowed,
    pairVertices (pairIndex e) = pairToFinset e := by
  intro e he
  simp only [Sidorenko.allowed, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pairIndex_sep_one : ∀ e ∈ Sidorenko.allowed,
    separationCount (pairIndex e) = 1 := by
  intro e he
  simp only [Sidorenko.allowed, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pairIndex_injective_on_allowed :
    ∀ e ∈ Sidorenko.allowed, ∀ f ∈ Sidorenko.allowed,
      pairIndex e = pairIndex f → e = f := by
  intro e he f hf heq
  have hset : pairToFinset e = pairToFinset f := by
    rw [← pairIndex_spec e he, ← pairIndex_spec f hf, heq]
  have hse := Sidorenko.allowed_member_sorted e he
  have hsf := Sidorenko.allowed_member_sorted f hf
  have hmem1 : e.1 ∈ pairToFinset f := hset ▸ (by simp [pairToFinset])
  have hmem2 : e.2 ∈ pairToFinset f := hset ▸ (by simp [pairToFinset])
  simp only [pairToFinset, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases e with ⟨a, b⟩; rcases f with ⟨c, d⟩
  change a < b at hse; change c < d at hsf
  simp only [Prod.mk.injEq]
  rcases hmem1 with rfl | rfl <;> rcases hmem2 with h | h
  · exfalso; dsimp only at h; rw [h] at hse; exact Nat.lt_irrefl _ hse
  · exact ⟨rfl, h⟩
  · exfalso; dsimp only at h; rw [h] at hse; exact Nat.lt_asymm hse hsf
  · exfalso; dsimp only at h; rw [h] at hse; exact Nat.lt_irrefl _ hse

theorem allowed_covers_sep_one : ∀ i : Fin 33,
    separationCount i = 1 → ∃ e ∈ Sidorenko.allowed, pairIndex e = i := by
  intro i hi
  fin_cases i <;>
    first
    | (exfalso; revert hi; decide)
    | (exact ⟨(0, 3), by decide, by decide⟩)
    | (exact ⟨(2, 3), by decide, by decide⟩)
    | (exact ⟨(0, 9), by decide, by decide⟩)
    | (exact ⟨(2, 9), by decide, by decide⟩)
    | (exact ⟨(0, 1), by decide, by decide⟩)
    | (exact ⟨(1, 3), by decide, by decide⟩)
    | (exact ⟨(2, 4), by decide, by decide⟩)
    | (exact ⟨(3, 4), by decide, by decide⟩)
    | (exact ⟨(1, 9), by decide, by decide⟩)
    | (exact ⟨(4, 9), by decide, by decide⟩)
    | (exact ⟨(1, 10), by decide, by decide⟩)
    | (exact ⟨(3, 10), by decide, by decide⟩)
    | (exact ⟨(3, 11), by decide, by decide⟩)
    | (exact ⟨(4, 11), by decide, by decide⟩)
    | (exact ⟨(1, 12), by decide, by decide⟩)
    | (exact ⟨(9, 12), by decide, by decide⟩)
    | (exact ⟨(8, 9), by decide, by decide⟩)
    | (exact ⟨(1, 7), by decide, by decide⟩)
    | (exact ⟨(7, 10), by decide, by decide⟩)
    | (exact ⟨(10, 11), by decide, by decide⟩)
    | (exact ⟨(8, 11), by decide, by decide⟩)
    | (exact ⟨(8, 12), by decide, by decide⟩)
    | (exact ⟨(5, 7), by decide, by decide⟩)
    | (exact ⟨(5, 11), by decide, by decide⟩)
    | (exact ⟨(6, 8), by decide, by decide⟩)
    | (exact ⟨(6, 11), by decide, by decide⟩)
    | (exact ⟨(6, 7), by decide, by decide⟩)
    | (exact ⟨(6, 12), by decide, by decide⟩)

theorem touches_iff_mem_pairVertices (e : Sidorenko.Pair) (he : e ∈ Sidorenko.allowed)
    (a : Fin 13) :
    Sidorenko.touches a e = true ↔ a ∈ pairVertices (pairIndex e) := by
  rw [pairIndex_spec e he]
  simp [Sidorenko.touches, pairToFinset]

theorem mem_incidentPairs_iff_touches (e : Sidorenko.Pair) (he : e ∈ Sidorenko.allowed)
    (a : Fin 13) :
    pairIndex e ∈ incidentPairs a ↔ Sidorenko.touches a e = true := by
  rw [incidentPairs, Finset.mem_filter]
  simp [touches_iff_mem_pairVertices e he a]

/-- `separationExcess h = 0` (proven on all surviving profiles in
`OAI.SidorenkoCounterexample.uniform_tail_dichotomy`) forces `h` to vanish outside
the 28 separation-1 pairs. -/
theorem support_of_separationExcess_zero (h : Fin 33 → ℕ)
    (hz : separationExcess h = 0) :
    ∀ i : Fin 33, separationCount i = 1 ∨ h i = 0 := by
  have hterm_nn (i : Fin 33) :
      0 ≤ ((separationCount i : ℝ) - 1) / 6 * triangular (h i) := by
    have hi : (1 : ℝ) ≤ separationCount i := by exact_mod_cast separationCount_pos i
    exact mul_nonneg (by linarith) (triangular_nonneg (Nat.cast_nonneg _))
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin 33)),
      ((separationCount i : ℝ) - 1) / 6 * triangular (h i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hz
  intro i
  by_cases hs : separationCount i = 1
  · exact Or.inl hs
  · right
    have hs2 : 2 ≤ separationCount i := by
      have hp := separationCount_pos i
      omega
    have hcoeff : ((separationCount i : ℝ) - 1) / 6 ≠ 0 := by
      have hsr : (2 : ℝ) ≤ separationCount i := by exact_mod_cast hs2
      linarith
    have hzero := hall i (Finset.mem_univ i)
    have htri : triangular (h i) = 0 := (mul_eq_zero.mp hzero).resolve_left hcoeff
    by_contra hne
    exact (ne_of_gt (triangular_pos (by exact_mod_cast Nat.pos_of_ne_zero hne))) htri

/-! ## Section 2: `Fintype` instance on `Sidorenko.Kind` and `StepSig` -/

def kindToFin5 : Sidorenko.Kind → Fin 5
  | .global => 0
  | .quiet  => 1
  | .left   => 2
  | .right  => 3
  | .both   => 4

def fin5ToKind : Fin 5 → Sidorenko.Kind
  | 0 => .global
  | 1 => .quiet
  | 2 => .left
  | 3 => .right
  | 4 => .both

def kindEquivFin5 : Sidorenko.Kind ≃ Fin 5 where
  toFun := kindToFin5
  invFun := fin5ToKind
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Sidorenko.Kind := Fintype.ofEquiv (Fin 5) kindEquivFin5.symm

theorem card_kind : Fintype.card Sidorenko.Kind = 5 :=
  Fintype.card_congr kindEquivFin5

abbrev StepSig := Sidorenko.Kind × Fin 13

theorem card_stepSig : Fintype.card StepSig = 65 := by
  rw [Fintype.card_prod, card_kind, Fintype.card_fin]

/-! ## Section 3: Exact `GL₂(𝔽_q)` ordered-basis count for `q ≥ 3` -/

theorem three_le_card_of_two_ne_zero {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) : 3 ≤ Fintype.card K := by
  classical
  have h01 : ({0, 1} : Finset K).card = 2 := by simp
  have hle : 2 ≤ Fintype.card K := by
    rw [← h01]
    exact Finset.card_le_univ _
  by_contra hlt
  have heq : Fintype.card K = 2 := by omega
  have huniv : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [h01, heq])
  have hmem : (2 : K) ∈ ({0, 1} : Finset K) := by
    rw [huniv]
    exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h20 | h21
  · exact h2 h20
  · have h10 : (1 : K) = 0 := by
      have h' : (1 : K) + 1 = 1 := by
        simpa [one_add_one_eq_two] using Finset.mem_singleton.mp h21
      exact add_left_cancel (h'.trans (add_zero (1 : K)).symm)
    exact one_ne_zero h10

section OrderedBasisCount
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- An ordered basis `(u, w)` of a 2-dimensional subspace `H`. -/
abbrev OrderedBasis (H : Submodule K E) :=
  {p : E × E // p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ 0 ∧ p.2 ∉ (K ∙ p.1)}

theorem orderedBasis_span_eq {H : Submodule K E} (hH : finrank K H = 2)
    (p : OrderedBasis H) :
    (K ∙ p.val.1) ⊔ (K ∙ p.val.2) = H := by
  have hle : (K ∙ p.val.1) ⊔ (K ∙ p.val.2) ≤ H :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr p.property.1)
      ((span_singleton_le_iff_mem _ _).mpr p.property.2.1)
  have hdim : finrank K ↥((K ∙ p.val.1) ⊔ (K ∙ p.val.2) : Submodule K E) = 2 := by
    rw [sup_comm, Sidorenko.finrank_insert, finrank_span_singleton p.property.2.2.1]
    simp [Sidorenko.indicator, p.property.2.2.2]
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hH.symm)

theorem natCard_submodule_eq_pow [Fintype K] [Finite E] (S : Submodule K E) :
    Nat.card S = Fintype.card K ^ finrank K S := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := S), Nat.card_eq_fintype_card]

theorem natCard_sdiff_submodule [Fintype K] [Finite E] {H S : Submodule K E}
    (hSH : S ≤ H) :
    Nat.card {y : E // y ∈ H ∧ y ∉ S} =
      Fintype.card K ^ finrank K H - Fintype.card K ^ finrank K S := by
  classical
  have hpart : Nat.card H = Nat.card {y : H // y.val ∈ S} + Nat.card {y : H // y.val ∉ S} :=
    (Nat.card_congr (Equiv.sumCompl (fun y : H => y.val ∈ S))).symm.trans Nat.card_sum
  have hsub : Nat.card {y : H // y.val ∈ S} = Nat.card S :=
    Nat.card_congr
      { toFun := fun y => ⟨y.val.val, y.property⟩
        invFun := fun y => ⟨⟨y.val, hSH y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcomp : Nat.card {y : E // y ∈ H ∧ y ∉ S} = Nat.card {y : H // y.val ∉ S} :=
    Nat.card_congr
      { toFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
        invFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcomp]
  rw [natCard_submodule_eq_pow H, hsub, natCard_submodule_eq_pow S] at hpart
  omega

theorem orderedBasis_card [Fintype K] [Finite E] {H : Submodule K E}
    (hH : finrank K H = 2) :
    Nat.card (OrderedBasis H) =
      (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
  classical
  let e : OrderedBasis H ≃
      Σ u : {x : E // x ∈ H ∧ x ∉ (⊥ : Submodule K E)},
        {y : E // y ∈ H ∧ y ∉ (K ∙ u.val)} :=
    { toFun := fun p =>
        ⟨⟨p.val.1, p.property.1, by simpa using p.property.2.2.1⟩,
         ⟨p.val.2, p.property.2.1, p.property.2.2.2⟩⟩
      invFun := fun q =>
        ⟨(q.1.val, q.2.val), q.1.property.1, q.2.property.1,
         by simpa using q.1.property.2, q.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  let _ : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber (u : {x : E // x ∈ H ∧ x ∉ (⊥ : Submodule K E)}) :
      Fintype.card {y : E // y ∈ H ∧ y ∉ (K ∙ u.val)} =
        Fintype.card K ^ 2 - Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    have hle : (K ∙ u.val) ≤ H := (span_singleton_le_iff_mem _ _).mpr u.property.1
    have hne : u.val ≠ 0 := by simpa using u.property.2
    rw [natCard_sdiff_submodule hle, hH, finrank_span_singleton hne, pow_one]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfirst : Fintype.card {x : E // x ∈ H ∧ x ∉ (⊥ : Submodule K E)} =
      Fintype.card K ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_sdiff_submodule (bot_le : (⊥ : Submodule K E) ≤ H),
      hH, finrank_bot, pow_zero]
  rw [hfirst]

theorem orderedBasis_card_lower [Fintype K] [Finite E] (h2 : (2 : K) ≠ 0)
    {H : Submodule K E} (hH : finrank K H = 2) :
    (Fintype.card K : ℝ) ^ 4 / 2 ≤ (Nat.card (OrderedBasis H) : ℝ) := by
  have hq3N : 3 ≤ Fintype.card K := three_le_card_of_two_ne_zero h2
  have hq3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq3N
  rw [orderedBasis_card hH, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ Fintype.card K ^ 2 by nlinarith),
    Nat.cast_sub (show Fintype.card K ≤ Fintype.card K ^ 2 by nlinarith)]
  push_cast
  have hfac : 0 ≤ ((Fintype.card K : ℝ) - 3) *
      ((Fintype.card K : ℝ) ^ 2 + (Fintype.card K : ℝ) + 1) :=
    mul_nonneg (sub_nonneg.mpr hq3) (by positivity)
  nlinarith

end OrderedBasisCount

/-! ## Section 4: Active pairs, `spanPrefix` helpers, and valid basis encoding -/

def activePairs (h : Fin 33 → ℕ) : List Sidorenko.Pair :=
  Sidorenko.allowed.filter fun e => h (pairIndex e) == 2

theorem activePairs_mem_allowed {h : Fin 33 → ℕ} {e : Sidorenko.Pair}
    (he : e ∈ activePairs h) : e ∈ Sidorenko.allowed :=
  (List.mem_filter.mp he).1

theorem activePairs_h_eq_two {h : Fin 33 → ℕ} {e : Sidorenko.Pair}
    (he : e ∈ activePairs h) : h (pairIndex e) = 2 := by
  simpa using (List.mem_filter.mp he).2

theorem activePairs_nodup (h : Fin 33 → ℕ) : (activePairs h).Nodup :=
  Sidorenko.allowed_nodup.filter _

theorem activePairs_length_le (h : Fin 33 → ℕ) : (activePairs h).length ≤ 28 :=
  (List.length_filter_le _ _).trans_eq Sidorenko.allowed_length

def slotEdges (h : Fin 33 → ℕ) : List Sidorenko.Pair :=
  (activePairs h).flatMap fun e => [e, e]

theorem slotEdges_length (h : Fin 33 → ℕ) :
    (slotEdges h).length = 2 * (activePairs h).length := by
  unfold slotEdges
  induction activePairs h with
  | nil => simp
  | cons e es ih =>
    simp [List.flatMap_cons, ih]
    omega

theorem slotEdges_mem_allowed {h : Fin 33 → ℕ} {e : Sidorenko.Pair}
    (he : e ∈ slotEdges h) : e ∈ Sidorenko.allowed := by
  unfold slotEdges at he
  rcases List.mem_flatMap.mp he with ⟨f, hf, hmem⟩
  simp at hmem
  rcases hmem with rfl | rfl <;> exact activePairs_mem_allowed hf

section SpanHelpers
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem mem_spanPrefix_of_mem {p : Sidorenko.Pair → Bool} {xs : List (Sidorenko.Entry E)}
    {e : Sidorenko.Pair} {x : E} (hmem : (e, x) ∈ xs) (hp : p e = true) :
    x ∈ Sidorenko.spanPrefix K p xs := by
  induction xs with
  | nil => cases hmem
  | cons ex xs ih =>
    obtain ⟨f, y⟩ := ex
    simp only [List.mem_cons] at hmem
    cases hpf : p f with
    | true =>
      simp only [Sidorenko.spanPrefix, hpf, ite_true]
      rcases hmem with heq | htail
      · cases heq
        exact mem_sup_left (mem_span_singleton_self x)
      · exact mem_sup_right (ih htail)
    | false =>
      simp only [Sidorenko.spanPrefix, hpf, Bool.false_eq_true, ite_false]
      rcases hmem with heq | htail
      · cases heq; rw [hp] at hpf; cases hpf
      · exact ih htail

theorem spanPrefix_le_of_forall {p : Sidorenko.Pair → Bool} {xs : List (Sidorenko.Entry E)}
    {S : Submodule K E} (h : ∀ e x, (e, x) ∈ xs → p e = true → x ∈ S) :
    Sidorenko.spanPrefix K p xs ≤ S := by
  induction xs with
  | nil => exact bot_le
  | cons ex xs ih =>
    obtain ⟨f, y⟩ := ex
    cases hpf : p f with
    | true =>
      simp only [Sidorenko.spanPrefix, hpf, ite_true]
      exact sup_le
        ((span_singleton_le_iff_mem _ _).mpr (h f y List.mem_cons_self hpf))
        (ih (fun e x hm hp => h e x (List.mem_cons_of_mem _ hm) hp))
    | false =>
      simp only [Sidorenko.spanPrefix, hpf, Bool.false_eq_true, ite_false]
      exact ih (fun e x hm hp => h e x (List.mem_cons_of_mem _ hm) hp)

theorem flatMap_pairSlots_filter (es : List Sidorenko.Pair) (p : Sidorenko.Pair → Bool)
    (basis : Sidorenko.Pair → Option (E × E))
    (hnone : ∀ e ∈ es, p e = false → basis e = none) :
    es.flatMap (Sidorenko.pairSlots basis) =
      (es.filter p).flatMap (Sidorenko.pairSlots basis) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases hp : p e with
    | true =>
      simp [List.flatMap_cons, List.filter_cons, hp,
        ih (fun f hf => hnone f (List.mem_cons_of_mem _ hf))]
    | false =>
      have hb := hnone e List.mem_cons_self hp
      simp [List.flatMap_cons, List.filter_cons, hp, Sidorenko.pairSlots, hb,
        ih (fun f hf => hnone f (List.mem_cons_of_mem _ hf))]

theorem flatMap_pairSlots_map_fst (es : List Sidorenko.Pair)
    (basis : Sidorenko.Pair → Option (E × E))
    (hsome : ∀ e ∈ es, (basis e).isSome = true) :
    (es.flatMap (Sidorenko.pairSlots basis)).map Prod.fst = es.flatMap (fun e => [e, e]) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hsome e List.mem_cons_self
    cases hb : basis e with
    | none => simp [hb] at he
    | some vw =>
      obtain ⟨u, w⟩ := vw
      simp [List.flatMap_cons, Sidorenko.pairSlots, hb,
        ih (fun f hf => hsome f (List.mem_cons_of_mem _ hf))]

theorem flatMap_pairSlots_inj {es : List Sidorenko.Pair} (hnodup : es.Nodup)
    {b₁ b₂ : Sidorenko.Pair → Option (E × E)}
    (hsame : ∀ e ∈ es, (b₁ e).isSome = (b₂ e).isSome)
    (heq : es.flatMap (Sidorenko.pairSlots b₁) = es.flatMap (Sidorenko.pairSlots b₂)) :
    ∀ e ∈ es, b₁ e = b₂ e := by
  induction es with
  | nil => intro e he; cases he
  | cons f fs ih =>
    rw [List.nodup_cons] at hnodup
    have hsf := hsame f List.mem_cons_self
    simp only [List.flatMap_cons] at heq
    cases h1 : b₁ f with
    | none =>
      cases h2 : b₂ f with
      | none =>
        simp only [Sidorenko.pairSlots, h1, h2, List.nil_append] at heq
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact h1.trans h2.symm
        · exact ih hnodup.2 (fun g hg => hsame g (List.mem_cons_of_mem _ hg)) heq e hmem
      | some vw => simp [h1, h2] at hsf
    | some vw₁ =>
      cases h2 : b₂ f with
      | none => simp [h1, h2] at hsf
      | some vw₂ =>
        obtain ⟨u₁, w₁⟩ := vw₁
        obtain ⟨u₂, w₂⟩ := vw₂
        simp only [Sidorenko.pairSlots, h1, h2, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨_, hu⟩, ⟨_, hw⟩, htail⟩ := heq
        subst hu; subst hw
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact h1.trans h2.symm
        · exact ih hnodup.2 (fun g hg => hsame g (List.mem_cons_of_mem _ hg)) htail e hmem

/-- Reconstruct the `i`-th pair subspace from a reversed-chronological entry list. -/
noncomputable def pairSpaceOfEntries (xs : List (Sidorenko.Entry E))
    (i : Fin 33) : Submodule K E :=
  Sidorenko.spanPrefix K (fun e => decide (pairIndex e = i)) xs

theorem incidentSpan_pairSpaceOfEntries_eq (xs : List (Sidorenko.Entry E))
    (hall : ∀ ex ∈ xs, ex.1 ∈ Sidorenko.allowed) (a : Fin 13) :
    incidentSpan (pairSpaceOfEntries (K := K) xs) a =
      Sidorenko.spanPrefix K (Sidorenko.touches a) xs := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    apply spanPrefix_le_of_forall
    intro e x hmem hidx
    have heq : pairIndex e = i := of_decide_eq_true hidx
    have ha : Sidorenko.touches a e = true :=
      (mem_incidentPairs_iff_touches e (hall (e, x) hmem) a).mp (heq ▸ hi)
    exact mem_spanPrefix_of_mem hmem ha
  · apply spanPrefix_le_of_forall
    intro e x hmem ha
    have hi : pairIndex e ∈ incidentPairs a :=
      (mem_incidentPairs_iff_touches e (hall (e, x) hmem) a).mpr ha
    have hx : x ∈ pairSpaceOfEntries (K := K) xs (pairIndex e) :=
      mem_spanPrefix_of_mem hmem (decide_eq_true rfl)
    exact Finset.le_sup (f := pairSpaceOfEntries (K := K) xs) hi hx

end SpanHelpers

section ProfileBasis
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (ω : LinearMap.BilinForm K E)

/-- Choice of an ordered basis `(u, w)` on every active pair of `h`. -/
abbrev ValidBasis (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h) :=
  (e : {e : Sidorenko.Pair // e ∈ activePairs h}) →
    OrderedBasis (pairSpaces ω L.val.val (pairIndex e.val))

noncomputable def toOptionBasis (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) (e : Sidorenko.Pair) : Option (E × E) :=
  if he : e ∈ activePairs h then some (b ⟨e, he⟩).val else none

theorem placed_toOptionBasis_map_fst (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    (Sidorenko.placed (toOptionBasis ω h L b)).map Prod.fst = (slotEdges h).reverse := by
  unfold Sidorenko.placed
  rw [flatMap_pairSlots_filter Sidorenko.allowed
    (fun e => h (pairIndex e) == 2) (toOptionBasis ω h L b)]
  · have hmap := flatMap_pairSlots_map_fst (activePairs h) (toOptionBasis ω h L b)
      (fun e he => by simp [toOptionBasis, he])
    rw [List.map_reverse]
    exact congrArg List.reverse hmap
  · intro e he hfalse
    have hnot : e ∉ activePairs h := by
      intro hm
      have ht := (List.mem_filter.mp hm).2
      rw [hfalse] at ht
      cases ht
    simp [toOptionBasis, hnot]

theorem placedActiveCount_toOptionBasis (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    Sidorenko.placedActiveCount (toOptionBasis ω h L b) = (activePairs h).length := by
  unfold Sidorenko.placedActiveCount activePairs
  have hcongr : ∀ es : List Sidorenko.Pair,
      (∀ e ∈ es, e ∈ Sidorenko.allowed) →
      es.countP (fun e => (toOptionBasis ω h L b e).isSome) =
        es.countP (fun e => h (pairIndex e) == 2) := by
    intro es hes
    induction es with
    | nil => rfl
    | cons e es ih =>
      have hmem := hes e List.mem_cons_self
      have htail := ih (fun f hf => hes f (List.mem_cons_of_mem _ hf))
      have hopt : (toOptionBasis ω h L b e).isSome = (h (pairIndex e) == 2) := by
        by_cases h2 : h (pairIndex e) = 2
        · have hm : e ∈ activePairs h := List.mem_filter.mpr ⟨hmem, by simp [h2]⟩
          simp [toOptionBasis, hm, h2]
        · have hn : e ∉ activePairs h := fun hm => h2 (activePairs_h_eq_two hm)
          simp [toOptionBasis, hn, h2]
      simp only [List.countP_cons, hopt, htail]
  rw [hcongr Sidorenko.allowed (fun _ he => he), List.countP_eq_length_filter]

theorem mem_placed_toOptionBasis_iff (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) (ex : Sidorenko.Entry E) :
    ex ∈ Sidorenko.placed (toOptionBasis ω h L b) ↔
      ∃ he : ex.1 ∈ activePairs h,
        ex.2 = (b ⟨ex.1, he⟩).val.1 ∨ ex.2 = (b ⟨ex.1, he⟩).val.2 := by
  unfold Sidorenko.placed
  rw [List.mem_reverse, List.mem_flatMap]
  constructor
  · rintro ⟨e, _he, hslot⟩
    by_cases hact : e ∈ activePairs h
    · simp [Sidorenko.pairSlots, toOptionBasis, hact] at hslot
      rcases hslot with h1 | h2
      · subst h1; exact ⟨hact, Or.inl rfl⟩
      · subst h2; exact ⟨hact, Or.inr rfl⟩
    · simp [Sidorenko.pairSlots, toOptionBasis, hact] at hslot
  · rintro ⟨hact, hvw⟩
    refine ⟨ex.1, activePairs_mem_allowed hact, ?_⟩
    simp [Sidorenko.pairSlots, toOptionBasis, hact]
    rcases hvw with h1 | h2
    · exact Or.inl (Prod.ext rfl h1)
    · exact Or.inr (Prod.ext rfl h2)

theorem pairSpaceOfEntries_placed_eq (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) :
    pairSpaceOfEntries (K := K) (Sidorenko.placed (toOptionBasis ω h L b)) =
      pairSpaces ω L.val.val := by
  funext i
  apply le_antisymm
  · apply spanPrefix_le_of_forall
    intro e x hmem hidx
    have heq : pairIndex e = i := of_decide_eq_true hidx
    obtain ⟨hact, hx⟩ := (mem_placed_toOptionBasis_iff ω h L b (e, x)).mp hmem
    rw [← heq]
    rcases hx with hx1 | hx2
    · dsimp only at hx1; rw [hx1]; exact (b ⟨e, hact⟩).property.1
    · dsimp only at hx2; rw [hx2]; exact (b ⟨e, hact⟩).property.2.1
  · rcases hh i with hi0 | hi2
    · have hbot : pairSpaces ω L.val.val i = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [L.val.property i, hi0])
      rw [hbot]; exact bot_le
    · have hsep : separationCount i = 1 :=
        (hsupp i).resolve_right (by omega)
      obtain ⟨e, he, hidx⟩ := allowed_covers_sep_one i hsep
      have hact : e ∈ activePairs h := List.mem_filter.mpr ⟨he, by simp [hidx, hi2]⟩
      have hdim : finrank K (pairSpaces ω L.val.val (pairIndex e)) = 2 := by
        rw [L.val.property (pairIndex e), hidx, hi2]
      have hspan := orderedBasis_span_eq hdim (b ⟨e, hact⟩)
      rw [← hidx, ← hspan]
      apply sup_le
      · rw [span_singleton_le_iff_mem]
        exact mem_spanPrefix_of_mem
          ((mem_placed_toOptionBasis_iff ω h L b (e, (b ⟨e, hact⟩).val.1)).mpr
            ⟨hact, Or.inl rfl⟩)
          (decide_eq_true rfl)
      · rw [span_singleton_le_iff_mem]
        exact mem_spanPrefix_of_mem
          ((mem_placed_toOptionBasis_iff ω h L b (e, (b ⟨e, hact⟩).val.2)).mpr
            ⟨hact, Or.inr rfl⟩)
          (decide_eq_true rfl)

theorem iSup_pairSpaces_eq_spanPrefix (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) :
    (⨆ i : Fin 33, pairSpaces ω L.val.val i) =
      Sidorenko.spanPrefix K Sidorenko.allPairs (Sidorenko.placed (toOptionBasis ω h L b)) := by
  rw [← pairSpaceOfEntries_placed_eq ω h hh hsupp L b]
  apply le_antisymm
  · exact iSup_le fun i =>
      Sidorenko.prefix_mono (fun _ _ => rfl) _
  · apply spanPrefix_le_of_forall
    intro e x hmem _
    exact le_iSup (pairSpaceOfEntries (K := K) (Sidorenko.placed (toOptionBasis ω h L b)))
      (pairIndex e) (mem_spanPrefix_of_mem hmem (decide_eq_true rfl))

theorem incidentSpan_pairSpaces_eq_spanPrefix (h : Fin 33 → ℕ)
    (hh : ∀ e, h e = 0 ∨ h e = 2) (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) (a : Fin 13) :
    incidentSpan (pairSpaces ω L.val.val) a =
      Sidorenko.spanPrefix K (Sidorenko.touches a) (Sidorenko.placed (toOptionBasis ω h L b)) := by
  rw [← pairSpaceOfEntries_placed_eq ω h hh hsupp L b]
  exact incidentSpan_pairSpaceOfEntries_eq _
    (fun ex hex => Sidorenko.placed_member_edge_allowed _ ex hex) a

theorem two_le_activePairs_of_nondirect (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) (L : NonDirectPairProfile ω h) :
    2 ≤ (activePairs h).length := by
  by_contra hlt
  have hle1 : (activePairs h).length ≤ 1 := by omega
  have hbot_of_not_act : ∀ i : Fin 33, (∀ e ∈ activePairs h, pairIndex e ≠ i) →
      pairSpaces ω L.val.val i = ⊥ := by
    intro i hnone
    rcases hh i with hi0 | hi2
    · exact Submodule.finrank_eq_zero.mp (by rw [L.val.property i, hi0])
    · exfalso
      have hsep := (hsupp i).resolve_right (by omega)
      obtain ⟨e, he, hidx⟩ := allowed_covers_sep_one i hsep
      have hact : e ∈ activePairs h := List.mem_filter.mpr ⟨he, by simp [hidx, hi2]⟩
      exact hnone e hact hidx
  have hind : iSupIndep (pairSpaces ω L.val.val) := by
    cases hlist : activePairs h with
    | nil =>
      intro i
      rw [hbot_of_not_act i (by simp [hlist])]
      exact disjoint_bot_left
    | cons e es =>
      have henil : es = [] := by
        rw [hlist, List.length_cons] at hle1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst henil
      intro i
      by_cases hi : i = pairIndex e
      · subst hi
        have hsup_bot : (⨆ j, ⨆ (_ : j ≠ pairIndex e), pairSpaces ω L.val.val j) = ⊥ := by
          apply le_antisymm _ bot_le
          refine iSup_le fun j => iSup_le fun hj => ?_
          rw [hbot_of_not_act j (by simp [hlist]; exact Ne.symm hj)]
        rw [hsup_bot]
        exact disjoint_bot_right
      · rw [hbot_of_not_act i (by simp [hlist]; exact Ne.symm hi)]
        exact disjoint_bot_left
  exact L.property hind

theorem validBasis_card_lower [Fintype K] [Finite E] (h2 : (2 : K) ≠ 0)
    (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h) :
    (Fintype.card K : ℝ) ^ (4 * (activePairs h).length) /
        (2 : ℝ) ^ (activePairs h).length ≤
      (Nat.card (ValidBasis ω h L) : ℝ) := by
  have hq0 : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  rw [ValidBasis, Nat.card_pi, Nat.cast_prod]
  have hfac (e : {e : Sidorenko.Pair // e ∈ activePairs h}) :
      (Fintype.card K : ℝ) ^ 4 / 2 ≤
        (Nat.card (OrderedBasis (pairSpaces ω L.val.val (pairIndex e.val))) : ℝ) := by
    have hdim : finrank K (pairSpaces ω L.val.val (pairIndex e.val)) = 2 := by
      rw [L.val.property (pairIndex e.val), activePairs_h_eq_two e.property]
    exact orderedBasis_card_lower h2 hdim
  have hprod :
      (∏ _e : {e : Sidorenko.Pair // e ∈ activePairs h}, (Fintype.card K : ℝ) ^ 4 / 2) ≤
        ∏ e : {e : Sidorenko.Pair // e ∈ activePairs h},
          (Nat.card (OrderedBasis (pairSpaces ω L.val.val (pairIndex e.val))) : ℝ) :=
    Finset.prod_le_prod
      (fun _ _ => by positivity)
      (fun e _ => hfac e)
  refine le_trans ?_ hprod
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, div_pow, ← pow_mul]

/-- Every entry in `placed (toOptionBasis h L b)` lies in `ω.orthogonal (A ⊔ B)`
relative to all earlier entries at its two endpoints. -/
theorem placed_entry_orthogonal (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    ∀ (later : List (Sidorenko.Entry E)) (e : Sidorenko.Pair) (x : E)
      (base : List (Sidorenko.Entry E)),
      later ++ (e, x) :: base = Sidorenko.placed (toOptionBasis ω h L b) →
      x ∈ ω.orthogonal
        (Sidorenko.spanPrefix K (Sidorenko.touches e.1) base ⊔
         Sidorenko.spanPrefix K (Sidorenko.touches e.2) base) := by
  intro later e x base hseq
  have hmem_x : (e, x) ∈ Sidorenko.placed (toOptionBasis ω h L b) := by
    rw [← hseq]; simp
  obtain ⟨he_act, hx_vw⟩ := (mem_placed_toOptionBasis_iff ω h L b (e, x)).mp hmem_x
  have hx_space : x ∈ pairSpaces ω L.val.val (pairIndex e) := by
    rcases hx_vw with hx1 | hx2
    · dsimp only at hx1; rw [hx1]; exact (b ⟨e, he_act⟩).property.1
    · dsimp only at hx2; rw [hx2]; exact (b ⟨e, he_act⟩).property.2.1
  have hhe : e ∈ Sidorenko.allowed := activePairs_mem_allowed he_act
  have hmem_end (a : Fin 13) (ha : Sidorenko.touches a e = true) :
      x ∈ (L.val.val a).val :=
    pairSpaces_le ω L.val.val (pairIndex e) a
      ((touches_iff_mem_pairVertices e hhe a).mp ha) hx_space
  have hspan_le (a : Fin 13) :
      Sidorenko.spanPrefix K (Sidorenko.touches a) base ≤ (L.val.val a).val := by
    apply spanPrefix_le_of_forall
    intro f y hf hfa
    have hmem_y : (f, y) ∈ Sidorenko.placed (toOptionBasis ω h L b) := by
      rw [← hseq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
    obtain ⟨hf_act, hy_vw⟩ := (mem_placed_toOptionBasis_iff ω h L b (f, y)).mp hmem_y
    have hy_space : y ∈ pairSpaces ω L.val.val (pairIndex f) := by
      rcases hy_vw with hy1 | hy2
      · dsimp only at hy1; rw [hy1]; exact (b ⟨f, hf_act⟩).property.1
      · dsimp only at hy2; rw [hy2]; exact (b ⟨f, hf_act⟩).property.2.1
    exact pairSpaces_le ω L.val.val (pairIndex f) a
      ((touches_iff_mem_pairVertices f (activePairs_mem_allowed hf_act) a).mp hfa) hy_space
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, LinearMap.add_apply]
  have h1 : ω u x = 0 := by
    have hxe : x ∈ ω.orthogonal (L.val.val e.1).val := by
      rw [(L.val.val e.1).property]
      exact hmem_end e.1 (by simp [Sidorenko.touches])
    exact hxe u (hspan_le e.1 hu)
  have h2 : ω w x = 0 := by
    have hxe : x ∈ ω.orthogonal (L.val.val e.2).val := by
      rw [(L.val.val e.2).property]
      exact hmem_end e.2 (by simp [Sidorenko.touches])
    exact hxe w (hspan_le e.2 hw)
  rw [h1, h2, add_zero]

end ProfileBasis

/-! ## Section 5: Plan matching, single-step cardinality bound, and exact exponent identity -/

def mkPlan : List Sidorenko.Pair → List StepSig → List (Sidorenko.Pair × StepSig)
  | e :: es, s :: ss => (e, s) :: mkPlan es ss
  | _, _ => []

theorem mkPlan_map_fst (es : List Sidorenko.Pair) (ss : List StepSig)
    (hlen : ss.length = es.length) :
    (mkPlan es ss).map Prod.fst = es := by
  induction es generalizing ss with
  | nil => rfl
  | cons e es ih =>
    cases ss with
    | nil => cases hlen
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [mkPlan, ih ss hlen]

def planGlobalDim : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (_, sig) :: rest => planGlobalDim rest + sig.1.g

def planLocalDim (a : Fin 13) : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (e, sig) :: rest =>
      planLocalDim a rest +
        (if a = e.1 then sig.1.l₁ else 0) +
        (if a = e.2 then sig.1.l₂ else 0)

def planResidualSum : List (Sidorenko.Pair × StepSig) → ℤ
  | [] => 0
  | (e, sig) :: rest =>
      let w : ℤ := planGlobalDim rest
      let v₁ : ℤ := planLocalDim e.1 rest
      let v₂ : ℤ := planLocalDim e.2 rest
      let pi : ℤ := sig.2.val
      (match sig.1 with
        | .global | .quiet => pi
        | .left   | .right => v₁ + v₂
        | .both            => w + v₁ + v₂) + planResidualSum rest

def planDefect : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (_, sig) :: rest =>
      planDefect rest + sig.1.singleBit + 2 * sig.1.bothBit

def stepChoiceExp (D : ℕ) (e : Sidorenko.Pair) (sig : StepSig)
    (rest : List (Sidorenko.Pair × StepSig)) : ℕ :=
  let w := planGlobalDim rest
  let v₁ := planLocalDim e.1 rest
  let v₂ := planLocalDim e.2 rest
  let pi := sig.2.val
  match sig.1 with
  | .global => 2 * D - (v₁ + v₂ - pi)
  | .quiet  => pi
  | .left   => v₂
  | .right  => v₁
  | .both   => w

def planChoiceExp (D : ℕ) : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (e, sig) :: rest => stepChoiceExp D e sig rest + planChoiceExp D rest

section PlanMatching
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (ω : LinearMap.BilinForm K E)

/-- Reversed-chronological entry list `xs` matches `plan` if every entry satisfies
symplectic orthogonality to the earlier endpoint spans and realizes the prescribed `(kind, pi)`. -/
def MatchesPlan :
    List (Sidorenko.Pair × StepSig) → List (Sidorenko.Entry E) → Prop
  | [], [] => True
  | (e, sig) :: rest, (e', x) :: xs =>
      e' = e ∧
      MatchesPlan rest xs ∧
      x ∈ ω.orthogonal
        (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊔
         Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs) ∧
      (Sidorenko.typeOf K xs e x).classify = sig.1 ∧
      finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊓
        Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs : Submodule K E) = sig.2.val
  | _, _ => False

theorem matchesPlan_map_fst {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    xs.map Prod.fst = plan.map Prod.fst := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, _, _⟩ := hm
      simp [heq, ih hrest]

theorem matchesPlan_globalDim {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    finrank K (Sidorenko.spanPrefix K Sidorenko.allPairs xs) = planGlobalDim plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => exact finrank_bot K E
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, _⟩ := hm
      have hbits := Sidorenko.typeOf_bits (K := K) xs e ex.2
      have hg : sig.1.g = Sidorenko.indicator (Sidorenko.spanPrefix K Sidorenko.allPairs xs) ex.2 := by
        rw [← hkind]; exact hbits.1
      simp only [Sidorenko.spanPrefix, Sidorenko.allPairs, ite_true, planGlobalDim]
      rw [show (if true = true then (K ∙ ex.2) ⊔ Sidorenko.spanPrefix K Sidorenko.allPairs xs
            else Sidorenko.spanPrefix K Sidorenko.allPairs xs) =
          (K ∙ ex.2) ⊔ Sidorenko.spanPrefix K Sidorenko.allPairs xs from rfl,
        Sidorenko.finrank_insert, ih hrest, hg]

theorem matchesPlan_localDim {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs)
    (hsort : ∀ p ∈ plan, p.1.1 < p.1.2) (a : Fin 13) :
    finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs) = planLocalDim a plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => exact finrank_bot K E
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, _⟩ := hm
      have hne : e.1 ≠ e.2 := ne_of_lt (hsort (e, sig) List.mem_cons_self)
      have hih := ih hrest (fun q hq => hsort q (List.mem_cons_of_mem _ hq))
      have hbits := Sidorenko.typeOf_bits (K := K) xs e ex.2
      have hl1 : sig.1.l₁ =
          Sidorenko.indicator (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs) ex.2 := by
        rw [← hkind]; exact hbits.2.1
      have hl2 : sig.1.l₂ =
          Sidorenko.indicator (Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs) ex.2 := by
        rw [← hkind]; exact hbits.2.2
      simp only [planLocalDim]
      rcases ex with ⟨e', x⟩; dsimp only at heq hbits hl1 hl2 ⊢; subst heq
      by_cases h1 : a = e'.1
      · have h2 : a ≠ e'.2 := h1 ▸ hne
        have ht : Sidorenko.touches a e' = true := by simp [Sidorenko.touches, h1]
        rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_left h1, ite_eq_right h2, Nat.add_zero,
          Sidorenko.finrank_insert, hih, hl1, ← h1]
      · by_cases h2 : a = e'.2
        · have ht : Sidorenko.touches a e' = true := by simp [Sidorenko.touches, h2]
          rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_right h1, ite_eq_left h2, Nat.add_zero,
            Sidorenko.finrank_insert, hih, hl2, ← h2]
        · have ht : Sidorenko.touches a e' = false := by simp [Sidorenko.touches, h1, h2]
          rw [Sidorenko.spanPrefix, ite_eq_right (by simp [ht]), ite_eq_right h1, ite_eq_right h2,
            Nat.add_zero, hih]

theorem matchesPlan_residualSum {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs)
    (hsort : ∀ p ∈ plan, p.1.1 < p.1.2) :
    ((Sidorenko.termsAfter K [] xs).map Sidorenko.Term.residual).sum = planResidualSum plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, hpi⟩ := hm
      rcases ex with ⟨e', x⟩; dsimp only at heq hkind hpi ⊢; subst e'
      have hsr : ∀ q ∈ rest, q.1.1 < q.1.2 := fun q hq => hsort q (List.mem_cons_of_mem _ hq)
      have hw := matchesPlan_globalDim ω hrest
      have hv1 := matchesPlan_localDim ω hrest hsr e.1
      have hv2 := matchesPlan_localDim ω hrest hsr e.2
      simp only [Sidorenko.termsAfter, List.append_nil, List.map_cons, List.sum_cons,
        planResidualSum]
      rw [ih hrest hsr]
      cases hk : sig.1 <;>
        simp only [Sidorenko.Term.residual, Sidorenko.termOf, hkind, hk, hw, hv1, hv2, hpi]

theorem matchesPlan_defect {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    (((Sidorenko.stepsAfter K [] xs).map fun s => s.kind.singleBit).sum +
      2 * ((Sidorenko.stepsAfter K [] xs).map fun s => s.kind.bothBit).sum) = planDefect plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, _⟩ := hm
      rcases ex with ⟨e', x⟩; dsimp only at heq hkind ⊢; subst heq
      simp only [Sidorenko.stepsAfter, Sidorenko.termsAfter, List.append_nil, List.map_cons,
        List.sum_cons, Sidorenko.termOf, hkind, planDefect]
      have hih := ih hrest
      simp only [Sidorenko.stepsAfter] at hih
      omega

theorem matchesPlan_finite [Finite E] (plan : List (Sidorenko.Pair × StepSig)) :
    Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω plan xs} := by
  induction plan with
  | nil =>
    refine Finite.of_injective (fun _ => ()) ?_
    intro ⟨a, ha⟩ ⟨b, hb⟩ _
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => exact False.elim hb
    | cons _ _ => exact False.elim ha
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    haveI : Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} := ih
    let f : {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} →
        E × {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} := fun x =>
      match x with
      | ⟨(e', v) :: xs, h⟩ => (v, ⟨xs, h.2.1⟩)
      | ⟨[], h⟩ => False.elim h
    refine Finite.of_injective f ?_
    intro ⟨a, ha⟩ ⟨b, hb⟩ hfeq
    cases a with
    | nil => exact False.elim ha
    | cons ea a' =>
      cases b with
      | nil => exact False.elim hb
      | cons eb b' =>
        simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hfeq
        have h1 : ea.1 = e := ha.1
        have h2 : eb.1 = e := hb.1
        have hea : ea = eb := Prod.ext (h1.trans h2.symm) hfeq.1
        exact Subtype.ext (by dsimp only; rw [hea, hfeq.2])

/-- Single-step cardinality bound for one vector matching `(e, sig)` above `xs`. -/
theorem step_card_le [Fintype K] [Finite E] (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (e : Sidorenko.Pair) (sig : StepSig) (rest : List (Sidorenko.Pair × StepSig))
    (hsort : ∀ p ∈ rest, p.1.1 < p.1.2)
    (xs : List (Sidorenko.Entry E)) (hxs : MatchesPlan ω rest xs) :
    Nat.card {x : E //
      x ∈ ω.orthogonal
        (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊔
         Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs) ∧
      (Sidorenko.typeOf K xs e x).classify = sig.1 ∧
      finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊓
        Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs : Submodule K E) = sig.2.val} ≤
      Fintype.card K ^ stepChoiceExp D e sig rest := by
  let A := Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs
  let B := Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs
  let G := Sidorenko.spanPrefix K Sidorenko.allPairs xs
  have hw : finrank K G = planGlobalDim rest := matchesPlan_globalDim ω hxs
  have hv1 : finrank K A = planLocalDim e.1 rest := matchesPlan_localDim ω hxs hsort e.1
  have hv2 : finrank K B = planLocalDim e.2 rest := matchesPlan_localDim ω hxs hsort e.2
  let P (x : E) : Prop :=
    x ∈ ω.orthogonal (A ⊔ B) ∧
    (Sidorenko.typeOf K xs e x).classify = sig.1 ∧
    finrank K ↥(A ⊓ B : Submodule K E) = sig.2.val
  have hbound_sub (S : Submodule K E) (n : ℕ) (hn : finrank K S = n)
      (hmem : ∀ x : E, P x → x ∈ S) :
      Nat.card {x : E // P x} ≤ Fintype.card K ^ n := by
    have hinj := Nat.card_le_card_of_injective
      (fun x : {x : E // P x} => (⟨x.val, hmem x.val x.property⟩ : S))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    rw [natCard_submodule_eq_pow S, hn] at hinj
    exact hinj
  change Nat.card {x : E // P x} ≤ Fintype.card K ^ stepChoiceExp D e sig rest
  by_cases hex : Nonempty {x : E // P x}
  · obtain ⟨⟨_x₀, _, _, hpi⟩⟩ := hex
    cases hk : sig.1 with
    | global =>
      refine hbound_sub (ω.orthogonal (A ⊔ B)) _ ?_ (fun x hx => hx.1)
      have hpi_le : sig.2.val ≤ planLocalDim e.1 rest := by
        rw [← hpi, ← hv1]; exact Submodule.finrank_mono inf_le_left
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
      rw [hv1, hv2, hpi] at hsup
      rw [ω.finrank_orthogonal hω (A ⊔ B), ← hD]
      unfold stepChoiceExp; rw [hk]; omega
    | quiet =>
      refine hbound_sub (A ⊓ B) _ (by simpa [stepChoiceExp, hk] using hpi) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hi1 : Sidorenko.indicator A x = 0 := hbits.2.1.symm
      have hi2 : Sidorenko.indicator B x = 0 := hbits.2.2.symm
      constructor
      · classical
        by_contra hna; simp [Sidorenko.indicator, hna] at hi1
      · classical
        by_contra hnb; simp [Sidorenko.indicator, hnb] at hi2
    | left =>
      refine hbound_sub B _ (by simpa [stepChoiceExp, hk] using hv2) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hi2 : Sidorenko.indicator B x = 0 := hbits.2.2.symm
      classical
      by_contra hnb; simp [Sidorenko.indicator, hnb] at hi2
    | right =>
      refine hbound_sub A _ (by simpa [stepChoiceExp, hk] using hv1) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hi1 : Sidorenko.indicator A x = 0 := hbits.2.1.symm
      classical
      by_contra hna; simp [Sidorenko.indicator, hna] at hi1
    | both =>
      refine hbound_sub G _ (by simpa [stepChoiceExp, hk] using hw) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hig : Sidorenko.indicator G x = 0 := hbits.1.symm
      classical
      by_contra hng; simp [Sidorenko.indicator, hng] at hig
  · haveI : IsEmpty {x : E // P x} := not_nonempty_iff.mp hex
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Inductive cardinality bound over all reversed-chronological sequences matching `plan`. -/
theorem matchesPlan_card_le [Fintype K] [Finite E] (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (plan : List (Sidorenko.Pair × StepSig)) (hsort : ∀ p ∈ plan, p.1.1 < p.1.2) :
    (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω plan xs} : ℝ) ≤
      (Fintype.card K : ℝ) ^ planChoiceExp D plan := by
  induction plan with
  | nil =>
    have hcard : Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω [] xs} ≤ 1 := by
      have hle := Nat.card_le_card_of_injective
        (fun (_ : {xs : List (Sidorenko.Entry E) // MatchesPlan ω [] xs}) => ())
        (by
          intro ⟨a, ha⟩ ⟨b, hb⟩ _
          cases a with
          | nil =>
            cases b with
            | nil => rfl
            | cons _ _ => exact False.elim hb
          | cons _ _ => exact False.elim ha)
      simpa using hle
    simpa [planChoiceExp] using (show (Nat.card _ : ℝ) ≤ 1 by exact_mod_cast hcard)
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    have hsr : ∀ q ∈ rest, q.1.1 < q.1.2 := fun q hq => hsort q (List.mem_cons_of_mem _ hq)
    haveI : Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} :=
      matchesPlan_finite ω rest
    let fiber (xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs}) :=
      {x : E //
        x ∈ ω.orthogonal
          (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs.val ⊔
           Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs.val) ∧
        (Sidorenko.typeOf K xs.val e x).classify = sig.1 ∧
        finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs.val ⊓
          Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs.val : Submodule K E) = sig.2.val}
    let enc : {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} →
        Σ xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs}, fiber xs := fun y =>
      match y with
      | ⟨(e', x) :: xs, hy⟩ => ⟨⟨xs, hy.2.1⟩, ⟨x, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩⟩
      | ⟨[], hy⟩ => False.elim hy
    have henc_inj : Function.Injective enc := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ hxy
      cases a with
      | nil => exact False.elim ha
      | cons ea a' =>
        cases b with
        | nil => exact False.elim hb
        | cons eb b' =>
          have hxs : a' = b' := congrArg (fun z => z.1.val) hxy
          have hx : ea.2 = eb.2 := by
            have := congrArg (fun z => (z.2.val : E)) hxy
            exact this
          have hf1 : ea.1 = e := ha.1
          have hf2 : eb.1 = e := hb.1
          have hea : ea = eb := Prod.ext (hf1.trans hf2.symm) hx
          exact Subtype.ext (by dsimp only; rw [hea, hxs])
    haveI : ∀ xs, Finite (fiber xs) := fun _ => inferInstance
    have hle_sig : (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} : ℝ) ≤
        Nat.card (Σ xs, fiber xs) := by
      exact_mod_cast Nat.card_le_card_of_injective enc henc_inj
    have hstep (xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs}) :
        (Nat.card (fiber xs) : ℝ) ≤ (Fintype.card K : ℝ) ^ stepChoiceExp D e sig rest := by
      exact_mod_cast step_card_le ω hω D hD e sig rest hsr xs.val xs.property
    calc
      (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} : ℝ)
        ≤ Nat.card (Σ xs, fiber xs) := hle_sig
      _ ≤ (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} : ℝ) *
            (Fintype.card K : ℝ) ^ stepChoiceExp D e sig rest :=
          real_card_sigma_le _ hstep
      _ ≤ (Fintype.card K : ℝ) ^ planChoiceExp D rest *
            (Fintype.card K : ℝ) ^ stepChoiceExp D e sig rest :=
          mul_le_mul_of_nonneg_right (ih hsr) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (Fintype.card K : ℝ) ^ planChoiceExp D ((e, sig) :: rest) := by
          rw [← pow_add, planChoiceExp, add_comm]

/-! ### Exact exponent telescoping identity -/

noncomputable def localTerm (D x : ℕ) : ℝ :=
  -(D : ℝ) * (x : ℝ) + (x : ℝ) * ((x : ℝ) - 1) / 2

theorem localTerm_succ (D x : ℕ) :
    localTerm D (x + 1) = localTerm D x - (D : ℝ) + (x : ℝ) := by
  unfold localTerm
  push_cast
  ring

theorem sum_localTerm_step (D : ℕ) (f : Fin 13 → ℕ) (a₁ a₂ : Fin 13) (hne : a₁ ≠ a₂)
    (g₁ g₂ : ℕ) :
    (∑ a : Fin 13, localTerm D (f a + (if a = a₁ then g₁ else 0) + (if a = a₂ then g₂ else 0))) =
      (∑ a : Fin 13, localTerm D (f a)) +
        (localTerm D (f a₁ + g₁) - localTerm D (f a₁)) +
        (localTerm D (f a₂ + g₂) - localTerm D (f a₂)) := by
  have hpt (a : Fin 13) :
      localTerm D (f a + (if a = a₁ then g₁ else 0) + (if a = a₂ then g₂ else 0)) =
        localTerm D (f a) +
          (if a = a₁ then localTerm D (f a₁ + g₁) - localTerm D (f a₁) else 0) +
          (if a = a₂ then localTerm D (f a₂ + g₂) - localTerm D (f a₂) else 0) := by
    by_cases h1 : a = a₁
    · have h2 : a ≠ a₂ := h1 ▸ hne
      subst h1; simp [h2]
    · by_cases h2 : a = a₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem plan_exp_identity {D : ℕ} (hD : 2 * D = finrank K E)
    {plan : List (Sidorenko.Pair × StepSig)}
    (hsort : ∀ p ∈ plan, p.1.1 < p.1.2)
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    (planChoiceExp D plan : ℝ) +
        containmentExponent D (fun a => planLocalDim a plan) =
      -(D : ℝ) * (planDefect plan : ℝ) + (planResidualSum plan : ℝ) := by
  induction plan generalizing xs with
  | nil =>
    simp [planChoiceExp, containmentExponent, localTerm, planLocalDim, planDefect, planResidualSum]
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, _, hpi⟩ := hm
      rcases ex with ⟨e', x⟩; dsimp only at heq hpi ⊢; subst e'
      have hsr : ∀ q ∈ rest, q.1.1 < q.1.2 := fun q hq => hsort q (List.mem_cons_of_mem _ hq)
      have hne : e.1 ≠ e.2 := ne_of_lt (hsort (e, sig) List.mem_cons_self)
      have hv1 := matchesPlan_localDim ω hrest hsr e.1
      have hv2 := matchesPlan_localDim ω hrest hsr e.2
      let A := Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs
      let B := Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs
      have hpi_le_v1 : sig.2.val ≤ planLocalDim e.1 rest := by
        rw [← hpi, ← hv1]; exact Submodule.finrank_mono inf_le_left
      have hsup_eq : planLocalDim e.1 rest + planLocalDim e.2 rest - sig.2.val =
          finrank K ↥(A ⊔ B : Submodule K E) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
        rw [hv1, hv2, hpi] at hsup
        omega
      have hsup_le : planLocalDim e.1 rest + planLocalDim e.2 rest - sig.2.val ≤ 2 * D := by
        rw [hsup_eq, hD]
        exact Submodule.finrank_le _
      have hih := ih hsr hrest
      have hstep_cont :
          containmentExponent D (fun a => planLocalDim a ((e, sig) :: rest)) =
            containmentExponent D (fun a => planLocalDim a rest) +
              (localTerm D (planLocalDim e.1 rest + sig.1.l₁) - localTerm D (planLocalDim e.1 rest)) +
              (localTerm D (planLocalDim e.2 rest + sig.1.l₂) - localTerm D (planLocalDim e.2 rest)) := by
        exact sum_localTerm_step D (fun a => planLocalDim a rest) e.1 e.2 hne sig.1.l₁ sig.1.l₂
      rw [hstep_cont]
      have hstep_cast :
          (planChoiceExp D ((e, sig) :: rest) : ℝ) =
            (stepChoiceExp D e sig rest : ℝ) + (planChoiceExp D rest : ℝ) := by
        simp [planChoiceExp]
      rw [hstep_cast]
      have hdef_cast :
          (planDefect ((e, sig) :: rest) : ℝ) =
            (planDefect rest : ℝ) + (sig.1.singleBit : ℝ) + 2 * (sig.1.bothBit : ℝ) := by
        simp [planDefect]
      rw [hdef_cast]
      have hres_cast :
          (planResidualSum ((e, sig) :: rest) : ℝ) =
            (match sig.1 with
              | .global | .quiet => (sig.2.val : ℝ)
              | .left   | .right => (planLocalDim e.1 rest : ℝ) + (planLocalDim e.2 rest : ℝ)
              | .both            => (planGlobalDim rest : ℝ) + (planLocalDim e.1 rest : ℝ) +
                  (planLocalDim e.2 rest : ℝ)) + (planResidualSum rest : ℝ) := by
        cases sig.1 <;> simp [planResidualSum] <;> ring
      rw [hres_cast]
      rcases sig with ⟨k, pi⟩
      cases hk : k with
      | global =>
        have hc : (stepChoiceExp D e (Sidorenko.Kind.global, pi) rest : ℝ) =
            2 * (D : ℝ) - ((planLocalDim e.1 rest : ℝ) + (planLocalDim e.2 rest : ℝ) -
              (pi.val : ℝ)) := by
          simp only [stepChoiceExp]
          rw [Nat.cast_sub hsup_le,
            Nat.cast_sub (show pi.val ≤ planLocalDim e.1 rest + planLocalDim e.2 rest by omega)]
          push_cast; rfl
        simp only [Sidorenko.Kind.l₁, Sidorenko.Kind.l₂, Sidorenko.Kind.singleBit,
          Sidorenko.Kind.bothBit, hk, Nat.cast_zero, Nat.cast_one] at hih ⊢
        rw [hc, localTerm_succ, localTerm_succ]
        linarith
      | quiet =>
        simp only [stepChoiceExp, Sidorenko.Kind.l₁, Sidorenko.Kind.l₂, Sidorenko.Kind.singleBit,
          Sidorenko.Kind.bothBit, hk, Nat.cast_zero, Nat.add_zero, sub_self] at hih ⊢
        linarith
      | left =>
        simp only [stepChoiceExp, Sidorenko.Kind.l₁, Sidorenko.Kind.l₂, Sidorenko.Kind.singleBit,
          Sidorenko.Kind.bothBit, hk, Nat.cast_zero, Nat.cast_one, Nat.add_zero, sub_self] at hih ⊢
        rw [localTerm_succ]
        linarith
      | right =>
        simp only [stepChoiceExp, Sidorenko.Kind.l₁, Sidorenko.Kind.l₂, Sidorenko.Kind.singleBit,
          Sidorenko.Kind.bothBit, hk, Nat.cast_zero, Nat.cast_one, Nat.add_zero, sub_self] at hih ⊢
        rw [localTerm_succ]
        linarith
      | both =>
        simp only [stepChoiceExp, Sidorenko.Kind.l₁, Sidorenko.Kind.l₂, Sidorenko.Kind.singleBit,
          Sidorenko.Kind.bothBit, hk, Nat.cast_zero, Nat.cast_one] at hih ⊢
        rw [localTerm_succ, localTerm_succ]
        linarith

/-! ### Extract the canonical signature sequence from any placed basis -/

theorem entry_pi_lt_thirteen (basis : Sidorenko.Pair → Option (E × E))
    (later : List (Sidorenko.Entry E)) (e : Sidorenko.Pair) (x : E)
    (base : List (Sidorenko.Entry E))
    (hseq : later ++ (e, x) :: base = Sidorenko.placed basis) :
    finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) base ⊓
      Sidorenko.spanPrefix K (Sidorenko.touches e.2) base : Submodule K E) < 13 := by
  have he_mem : e ∈ Sidorenko.allowed :=
    Sidorenko.placed_member_edge_allowed basis (e, x) (by rw [← hseq]; simp)
  have hle_deg : finrank K (Sidorenko.spanPrefix K (Sidorenko.touches e.1) base) ≤
      2 * Sidorenko.degree e.1 := by
    calc
      finrank K (Sidorenko.spanPrefix K (Sidorenko.touches e.1) base)
        = Sidorenko.growth K (Sidorenko.touches e.1) (Sidorenko.touches e.1) base :=
            Sidorenko.finrank_prefix _ _
      _ ≤ base.countP (fun ex => Sidorenko.touches e.1 ex.1) := by
            clear hseq he_mem
            induction base with
            | nil => simp [Sidorenko.growth]
            | cons ex bs ih =>
              obtain ⟨f, y⟩ := ex
              cases hf : Sidorenko.touches e.1 f with
              | false => simp [Sidorenko.growth, hf, List.countP_cons, ih]
              | true =>
                have hi := Sidorenko.indicator_le_one (K := K)
                  (Sidorenko.spanPrefix K (Sidorenko.touches e.1) bs) y
                simp only [Sidorenko.growth, hf, ite_true, List.countP_cons]
                omega
      _ ≤ (Sidorenko.placed basis).countP (fun ex => Sidorenko.touches e.1 ex.1) := by
            rw [← hseq, List.countP_append, List.countP_cons]; omega
      _ ≤ 2 * Sidorenko.degree e.1 := Sidorenko.placed_slots basis e.1
  have hdeg_le : Sidorenko.degree e.1 ≤ 6 := by
    have ha : ∀ a : Fin 13, Sidorenko.degree a ≤ 6 := by decide
    exact ha e.1
  have hinf := Submodule.finrank_mono
    (inf_le_left : Sidorenko.spanPrefix K (Sidorenko.touches e.1) base ⊓
      Sidorenko.spanPrefix K (Sidorenko.touches e.2) base ≤
      Sidorenko.spanPrefix K (Sidorenko.touches e.1) base)
  omega

noncomputable def extractSigs (xs : List (Sidorenko.Entry E)) : List StepSig :=
  match xs with
  | [] => []
  | (e, x) :: rest =>
      let t := Sidorenko.termOf K e x rest
      (t.step.kind, ⟨t.pi % 13, Nat.mod_lt _ (by decide)⟩) :: extractSigs rest

theorem extractSigs_length (xs : List (Sidorenko.Entry E)) :
    (extractSigs (K := K) xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e, x⟩ := ex
    simp [extractSigs, ih]

theorem matchesPlan_extractSigs (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    ∀ (later xs : List (Sidorenko.Entry E)),
      later ++ xs = Sidorenko.placed (toOptionBasis ω h L b) →
      MatchesPlan ω (mkPlan (xs.map Prod.fst) (extractSigs (K := K) xs)) xs := by
  intro later xs
  induction xs generalizing later with
  | nil => intro _; trivial
  | cons ex xs ih =>
    obtain ⟨e, x⟩ := ex
    intro hseq
    have hlt := entry_pi_lt_thirteen (K := K) (toOptionBasis ω h L b) later e x xs hseq
    have horth := placed_entry_orthogonal ω h L b later e x xs hseq
    have htail : (later ++ [(e, x)]) ++ xs = Sidorenko.placed (toOptionBasis ω h L b) := by
      simpa [List.append_assoc] using hseq
    refine ⟨rfl, ih (later ++ [(e, x)]) htail, horth, rfl, ?_⟩
    exact (Nat.mod_eq_of_lt hlt).symm

/-- Bridge from `∑ a, finrank (spanPrefix (touches a) xs)` to `stepsAfter.map (l₁ + l₂)`. -/
theorem sum_local_finrank_eq_stepsAfter (xs : List (Sidorenko.Entry E))
    (hsort : ∀ ex ∈ xs, ex.1.1 < ex.1.2) :
    (∑ a : Fin 13, finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs)) =
      ((Sidorenko.stepsAfter K [] xs).map fun s => s.kind.l₁ + s.kind.l₂).sum := by
  induction xs with
  | nil =>
    simp only [Sidorenko.spanPrefix, Sidorenko.stepsAfter, Sidorenko.termsAfter,
      List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun _ _ => finrank_bot K E
  | cons ex xs ih =>
    obtain ⟨e, x⟩ := ex
    have hne : e.1 ≠ e.2 := ne_of_lt (hsort (e, x) List.mem_cons_self)
    have hsr : ∀ ey ∈ xs, ey.1.1 < ey.1.2 := fun ey hy => hsort ey (List.mem_cons_of_mem _ hy)
    have hbits := Sidorenko.typeOf_bits (K := K) xs e x
    have hpt (a : Fin 13) :
        finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) ((e, x) :: xs)) =
          finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs) +
            (if a = e.1 then (Sidorenko.typeOf K xs e x).classify.l₁ else 0) +
            (if a = e.2 then (Sidorenko.typeOf K xs e x).classify.l₂ else 0) := by
      by_cases h1 : a = e.1
      · have h2 : a ≠ e.2 := h1 ▸ hne
        have ht : Sidorenko.touches a e = true := by simp [Sidorenko.touches, h1]
        rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_left h1, ite_eq_right h2, Nat.add_zero,
          Sidorenko.finrank_insert, hbits.2.1]
        simp only [Sidorenko.typeOf, h1]
      · by_cases h2 : a = e.2
        · have ht : Sidorenko.touches a e = true := by simp [Sidorenko.touches, h2]
          rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_right h1, ite_eq_left h2, Nat.add_zero,
            Sidorenko.finrank_insert, hbits.2.2]
          simp only [Sidorenko.typeOf, h2]
        · have ht : Sidorenko.touches a e = false := by simp [Sidorenko.touches, h1, h2]
          rw [Sidorenko.spanPrefix, ite_eq_right (by simp [ht]), ite_eq_right h1, ite_eq_right h2,
            Nat.add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ih hsr]
    simp only [Sidorenko.stepsAfter, Sidorenko.termsAfter, List.append_nil, List.map_cons,
      List.sum_cons, Sidorenko.termOf]
    omega

theorem defect_pos_of_nondirect (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) :
    1 ≤ (((Sidorenko.stepsAfter K [] (Sidorenko.placed (toOptionBasis ω h L b))).map
        fun s => s.kind.singleBit).sum : ℤ) +
      2 * ((Sidorenko.searchOrder.map
        (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L b))).sum : ℤ) := by
  let xs := Sidorenko.placed (toOptionBasis ω h L b)
  have hstrict := indexed_strict_span (pairSpaces ω L.val.val) L.property
  rw [iSup_pairSpaces_eq_spanPrefix ω h hh hsupp L b] at hstrict
  have hsum : (∑ a : Fin 13, finrank K (incidentSpan (pairSpaces ω L.val.val) a)) =
      ∑ a : Fin 13, finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs) :=
    Finset.sum_congr rfl fun a _ =>
      congrArg (fun S : Submodule K E => finrank K S)
        (incidentSpan_pairSpaces_eq_spanPrefix ω h hh hsupp L b a)
  rw [hsum] at hstrict
  have hsort : ∀ ex ∈ xs, ex.1.1 < ex.1.2 := fun ex hex =>
    Sidorenko.allowed_member_sorted ex.1 (Sidorenko.placed_member_edge_allowed _ ex hex)
  rw [sum_local_finrank_eq_stepsAfter xs hsort] at hstrict
  have hsub : 1 ≤ ((Sidorenko.stepsAfter K [] xs).map (fun s => s.kind.l₁ + s.kind.l₂)).sum -
      2 * finrank K (Sidorenko.spanPrefix K Sidorenko.allPairs xs) :=
    Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hstrict)
  have hid : ((Sidorenko.stepsAfter K [] xs).map (fun s => s.kind.l₁ + s.kind.l₂)).sum -
      2 * finrank K (Sidorenko.spanPrefix K Sidorenko.allPairs xs) =
    ((Sidorenko.stepsAfter K [] xs).map fun s => s.kind.singleBit).sum +
      2 * (Sidorenko.searchOrder.map
        (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L b))).sum :=
    Sidorenko.placed_defect_profile_identity (K := K) (toOptionBasis ω h L b)
  rw [hid] at hsub
  have hsum_int : ∀ l : List Sidorenko.Step,
      (((l.map fun s => s.kind.singleBit).sum : ℕ) : ℤ) =
        (l.map fun s => (s.kind.singleBit : ℤ)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hsubZ : (1 : ℤ) ≤
      ((Sidorenko.stepsAfter K [] xs).map fun s => (s.kind.singleBit : ℤ)).sum +
        2 * ((Sidorenko.searchOrder.map
          (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L b))).sum : ℤ) := by
    have h1 := Int.ofNat_le.mpr hsub
    rw [Int.ofNat_add, Int.ofNat_mul, hsum_int] at h1
    exact h1
  exact hsubZ

theorem placed_bothCount_eq_step_bothBit (basis : Sidorenko.Pair → Option (E × E)) :
    (Sidorenko.searchOrder.map (Sidorenko.placedBothCount (K := K) basis)).sum =
      ((Sidorenko.stepsAfter K [] (Sidorenko.placed basis)).map fun s => s.kind.bothBit).sum := by
  have h1 := Sidorenko.placed_both_count_after_eq_profile (K := K) basis
  have h2 := Sidorenko.bothCountAfter_eq_terms (K := K) [] (Sidorenko.placed basis)
  rw [← h1, h2, Sidorenko.stepsAfter]
  simp [List.map_map, Function.comp_def]

end PlanMatching

/-! ## Section 6: Main Bridge Theorems -/

section MainBridge
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable [Fintype K] [Finite E] (ω : LinearMap.BilinForm K E)

/-- The canonical bridge constant `2^28 * 65^56`, completely independent of `D` and `q`. -/
def bridgeFactor : ℝ := 2 ^ 28 * 65 ^ 56

theorem one_le_bridgeFactor : (1 : ℝ) ≤ bridgeFactor := by
  unfold bridgeFactor
  have h1 : (1 : ℝ) ≤ 2 ^ 28 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 65 ^ 56 := one_le_pow₀ (by norm_num)
  nlinarith

theorem one_le_lagrangianConstant (D : ℕ) : (1 : ℝ) ≤ lagrangianConstant D := by
  unfold lagrangianConstant
  have h1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Parametric Bridge Theorem.**
Given any integer constant `C : ℕ` and any proof that every non-direct placed basis satisfies
`-D * d + R - 2 * m ≤ -D + C` (for all `D ≥ D₀`, `d ≥ 1`, `m ≥ 2`), the exact cardinality of
`OAI.SidorenkoCounterexample.NonDirectPairProfile ω h` (for any `h : Fin 33 → ℕ` with
`h e ∈ {0, 2}` supported on the 28 separation-1 pairs) obeys the `Spans.lean` bound with
exponent `-(D : ℝ) + C` and constant `2^28 * 65^56 * (lagrangianConstant D)^13`. -/
theorem nondirectPairProfile_card_bound_of_transfer
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (C : ℤ)
    (htransfer : ∀ (basis : Sidorenko.Pair → Option (E × E)),
      let m : ℤ := Sidorenko.placedActiveCount basis
      let d : ℤ := (((Sidorenko.stepsAfter K [] (Sidorenko.placed basis)).map
          fun s => s.kind.singleBit).sum : ℤ) +
        2 * ((Sidorenko.searchOrder.map
          (Sidorenko.placedBothCount (K := K) basis)).sum : ℤ)
      let R : ℤ := -2 * m +
        ((Sidorenko.termsAfter K [] (Sidorenko.placed basis)).map Sidorenko.Term.residual).sum
      2 ≤ m → 1 ≤ d → -(D : ℤ) * d + R - 2 * m ≤ -(D : ℤ) + C) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
  classical
  let es := (slotEdges h).reverse
  let m := (activePairs h).length
  have hm_le : m ≤ 28 := activePairs_length_le h
  have hes_len : es.length = 2 * m := by
    simp [es, slotEdges_length, m]
  have hq_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hes_sort : ∀ e ∈ es, e.1 < e.2 := by
    intro e he
    have hm' : e ∈ slotEdges h := List.mem_reverse.mp he
    exact Sidorenko.allowed_member_sorted e (slotEdges_mem_allowed hm')
  have hes_allowed : ∀ e ∈ es, e ∈ Sidorenko.allowed := by
    intro e he
    exact slotEdges_mem_allowed (List.mem_reverse.mp he)
  -- Type of valid (L, basis) pairs and their trace-indexed codomain.
  let Total := Σ L : NonDirectPairProfile ω h, ValidBasis ω h L
  let planOf (ss : Fin es.length → StepSig) := mkPlan es (List.ofFn ss)
  let PlanFiber (ss : Fin es.length → StepSig) :=
    Σ xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs},
      FamilyContainment ω (pairSpaceOfEntries (K := K) xs.val)
  -- Step 1: Lower bound `Total` by `q^(4m) / 2^m * Nat.card (NonDirectPairProfile ω h)`.
  have htotal_lower :
      (Nat.card (NonDirectPairProfile ω h) : ℝ) *
          ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m) ≤
        (Nat.card Total : ℝ) := by
    letI : Fintype (NonDirectPairProfile ω h) := Fintype.ofFinite _
    letI (L : NonDirectPairProfile ω h) : Fintype (ValidBasis ω h L) := Fintype.ofFinite _
    simp only [Total, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    calc
      (Fintype.card (NonDirectPairProfile ω h) : ℝ) *
          ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m)
        = ∑ _L : NonDirectPairProfile ω h,
            ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m) := by simp
      _ ≤ ∑ L : NonDirectPairProfile ω h, (Fintype.card (ValidBasis ω h L) : ℝ) :=
            Finset.sum_le_sum fun L _ => by
              simpa only [Nat.card_eq_fintype_card, m] using validBasis_card_lower ω h2 h L
  -- Step 2: Encode each `(L, b)` into its signature trace, entry list, and containing Lagrangians.
  let encodeSig (x : Total) : Fin es.length → StepSig := fun k =>
    let xs := Sidorenko.placed (toOptionBasis ω h x.1 x.2)
    have hlen : (extractSigs (K := K) xs).length = es.length := by
      rw [extractSigs_length]
      have hf := placed_toOptionBasis_map_fst ω h x.1 x.2
      have h := congrArg List.length hf
      simpa only [List.length_map] using h
    (extractSigs (K := K) xs)[k.val]'(by rw [hlen]; exact k.isLt)
  have hofFn_encodeSig (x : Total) :
      List.ofFn (encodeSig x) =
        extractSigs (K := K) (Sidorenko.placed (toOptionBasis ω h x.1 x.2)) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, extractSigs_length]
      have hlen_eq := congrArg List.length (placed_toOptionBasis_map_fst ω h x.1 x.2)
      have h' : (Sidorenko.placed (toOptionBasis ω h x.1 x.2)).length = es.length := by
        simpa only [List.length_map] using hlen_eq
      exact h'.symm
    · intro i h1 h2
      simp [encodeSig]
  let encode (x : Total) : Σ ss : Fin es.length → StepSig, PlanFiber ss := by
    refine ⟨encodeSig x, ?_⟩
    let xs := Sidorenko.placed (toOptionBasis ω h x.1 x.2)
    have hf : xs.map Prod.fst = es := placed_toOptionBasis_map_fst ω h x.1 x.2
    have hmat : MatchesPlan ω (planOf (encodeSig x)) xs := by
      dsimp only [planOf]
      rw [hofFn_encodeSig x, ← hf]
      exact matchesPlan_extractSigs ω h x.1 x.2 [] xs rfl
    have hcont : FamilyContainment ω (pairSpaceOfEntries (K := K) xs) := by
      rw [pairSpaceOfEntries_placed_eq ω h hh hsupp x.1 x.2]
      intro a
      exact ⟨x.1.val.val a, incidentPairSpaces_le ω x.1.val.val a⟩
    exact ⟨⟨xs, hmat⟩, hcont⟩
  have henc_inj : Function.Injective encode := by
    intro ⟨L₁, b₁⟩ ⟨L₂, b₂⟩ heq
    have hLval : L₁.val.val = L₂.val.val := by
      have hsub := congrArg (fun z : Σ ss, PlanFiber ss => fun a => (z.2.2 a).val) heq
      simpa only [encode] using hsub
    have hL : L₁ = L₂ := Subtype.ext (Subtype.ext hLval)
    subst hL
    have hxs : Sidorenko.placed (toOptionBasis ω h L₁ b₁) =
        Sidorenko.placed (toOptionBasis ω h L₁ b₂) :=
      congrArg (fun z : Σ ss, PlanFiber ss => z.2.1.val) heq
    have hflat : Sidorenko.allowed.flatMap (Sidorenko.pairSlots (toOptionBasis ω h L₁ b₁)) =
        Sidorenko.allowed.flatMap (Sidorenko.pairSlots (toOptionBasis ω h L₁ b₂)) := by
      unfold Sidorenko.placed at hxs
      exact List.reverse_injective hxs
    have hsame : ∀ e ∈ Sidorenko.allowed,
        (toOptionBasis ω h L₁ b₁ e).isSome = (toOptionBasis ω h L₁ b₂ e).isSome := by
      intro e _
      by_cases ha : e ∈ activePairs h <;> simp [toOptionBasis, ha]
    have hopt := flatMap_pairSlots_inj Sidorenko.allowed_nodup hsame hflat
    have hb : b₁ = b₂ := by
      funext ⟨e, he⟩
      have ho := hopt e (activePairs_mem_allowed he)
      simp only [toOptionBasis, he, ↓reduceDIte, Option.some.injEq] at ho
      exact Subtype.ext ho
    subst hb; rfl
  -- Step 3: Bound every signature fiber.
  have hfiber_bound (ss : Fin es.length → StepSig) :
      (Nat.card {x : Total // encodeSig x = ss} : ℝ) ≤
        (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) := by
    by_cases hex : Nonempty {x : Total // encodeSig x = ss}
    · obtain ⟨⟨⟨L₀, b₀⟩, hss₀⟩⟩ := hex
      let xs₀ := Sidorenko.placed (toOptionBasis ω h L₀ b₀)
      have hf₀ : xs₀.map Prod.fst = es := placed_toOptionBasis_map_fst ω h L₀ b₀
      have hmat₀ : MatchesPlan ω (planOf ss) xs₀ := by
        change MatchesPlan ω (mkPlan es (List.ofFn ss)) xs₀
        rw [← hss₀, hofFn_encodeSig ⟨L₀, b₀⟩, ← hf₀]
        exact matchesPlan_extractSigs ω h L₀ b₀ [] xs₀ rfl
      have hpsort : ∀ p ∈ planOf ss, p.1.1 < p.1.2 := by
        intro p hp
        have hm' : p.1 ∈ (planOf ss).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
        rw [mkPlan_map_fst es (List.ofFn ss) (by simp)] at hm'
        exact hes_sort p.1 hm'
      -- Bound the codomain fiber `PlanFiber ss`.
      haveI : Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs} :=
        matchesPlan_finite ω (planOf ss)
      have hcont_bound :
          ∀ xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs},
            (Nat.card (FamilyContainment ω (pairSpaceOfEntries (K := K) xs.val)) : ℝ) ≤
              (lagrangianConstant D) ^ 13 *
                (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
                (Fintype.card K : ℝ) ^ containmentExponent D (fun a => planLocalDim a (planOf ss)) := by
        intro xs
        have hall_xs : ∀ ex ∈ xs.val, ex.1 ∈ Sidorenko.allowed := by
          intro ex hex'
          have hm' : ex.1 ∈ xs.val.map Prod.fst := List.mem_map.mpr ⟨ex, hex', rfl⟩
          rw [matchesPlan_map_fst ω xs.property,
            mkPlan_map_fst es (List.ofFn ss) (by simp)] at hm'
          exact hes_allowed ex.1 hm'
        refine familyContainment_card_bound ω h2 ha hω D hD _ _ (fun a => ?_)
        rw [incidentSpan_pairSpaceOfEntries_eq xs.val hall_xs a]
        exact matchesPlan_localDim ω xs.property hpsort a
      let finj : {x : Total // encodeSig x = ss} → PlanFiber ss := fun ⟨x, hx⟩ =>
        hx ▸ (encode x).2
      have hfinj : Function.Injective finj := by
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        apply Subtype.ext
        apply henc_inj
        have h1 : encode x₁ = ⟨ss, finj ⟨x₁, hx₁⟩⟩ := by
          cases hx₁; rfl
        have h2 : encode x₂ = ⟨ss, finj ⟨x₂, hx₂⟩⟩ := by
          cases hx₂; rfl
        rw [h1, h2, heq]
      have hcard_le : (Nat.card {x : Total // encodeSig x = ss} : ℝ) ≤
          (Nat.card (PlanFiber ss) : ℝ) := by
        exact_mod_cast Nat.card_le_card_of_injective finj hfinj
      have hplan_le := real_card_sigma_le _ hcont_bound
      have hxs_le := matchesPlan_card_le ω hω D hD (planOf ss) hpsort
      have hc_nn : 0 ≤ (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ containmentExponent D (fun a => planLocalDim a (planOf ss)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (lagrangianConstant_pos D).le _)
          (pow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hq_pos.le _)
      -- Apply the exponent identity and residual transfer at witness `(L₀, b₀)`.
      have hexp_id := plan_exp_identity ω hD hpsort hmat₀
      have hres_eq := matchesPlan_residualSum ω hmat₀ hpsort
      have hdef_eq := matchesPlan_defect ω hmat₀
      have hboth_eq := placed_bothCount_eq_step_bothBit (K := K) (toOptionBasis ω h L₀ b₀)
      have hm_eq := placedActiveCount_toOptionBasis ω h L₀ b₀
      have hm_ge2 : (2 : ℤ) ≤ (Sidorenko.placedActiveCount (toOptionBasis ω h L₀ b₀) : ℤ) := by
        rw [hm_eq]; exact_mod_cast two_le_activePairs_of_nondirect ω h hh hsupp L₀
      have hd_ge1 : (1 : ℤ) ≤
          (((Sidorenko.stepsAfter K [] xs₀).map fun s => s.kind.singleBit).sum : ℤ) +
          2 * ((Sidorenko.searchOrder.map
            (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L₀ b₀))).sum : ℤ) :=
        defect_pos_of_nondirect ω h hh hsupp L₀ b₀
      have htr := htransfer (toOptionBasis ω h L₀ b₀) hm_ge2 hd_ge1
      have htr_real :
          (planChoiceExp D (planOf ss) : ℝ) +
              containmentExponent D (fun a => planLocalDim a (planOf ss)) ≤
            -(D : ℝ) + (C : ℝ) + 4 * (m : ℝ) := by
        have htrR := (Int.cast_le (R := ℝ)).mpr htr
        have hdef_nat : planDefect (planOf ss) =
            ((Sidorenko.stepsAfter K [] xs₀).map fun s => s.kind.singleBit).sum +
              2 * (Sidorenko.searchOrder.map
                (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L₀ b₀))).sum := by
          rw [hboth_eq]; exact hdef_eq.symm
        have hdefR : (planDefect (planOf ss) : ℝ) =
            ((((Sidorenko.stepsAfter K [] xs₀).map fun s => s.kind.singleBit).sum : ℕ) : ℝ) +
              2 * (((Sidorenko.searchOrder.map
                (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L₀ b₀))).sum : ℕ) : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hdef_nat
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
        have hresR : (planResidualSum (planOf ss) : ℝ) =
            ((((Sidorenko.termsAfter K [] xs₀).map Sidorenko.Term.residual).sum : ℤ) : ℝ) :=
          congrArg (Int.cast (R := ℝ)) hres_eq.symm
        have hsum_int : ∀ l : List Sidorenko.Step,
            (((l.map fun s => s.kind.singleBit).sum : ℕ) : ℤ) =
              (l.map fun s => (s.kind.singleBit : ℤ)).sum := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        have hcast_lhs :
            ((-(D : ℤ) *
              (((Sidorenko.stepsAfter K [] xs₀).map fun s => (s.kind.singleBit : ℤ)).sum +
                2 * ((Sidorenko.searchOrder.map
                  (Sidorenko.placedBothCount (K := K) (toOptionBasis ω h L₀ b₀))).sum : ℤ)) +
              (-2 * (Sidorenko.placedActiveCount (toOptionBasis ω h L₀ b₀) : ℤ) +
                ((Sidorenko.termsAfter K [] xs₀).map Sidorenko.Term.residual).sum) -
              2 * (Sidorenko.placedActiveCount (toOptionBasis ω h L₀ b₀) : ℤ) : ℤ) : ℝ) =
            -(D : ℝ) * (planDefect (planOf ss) : ℝ) +
              (planResidualSum (planOf ss) : ℝ) - 4 * (m : ℝ) := by
          rw [← hsum_int, hm_eq, hdefR, hresR]
          simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
            Int.cast_ofNat]
          ring
        have hcast_rhs : ((-(D : ℤ) + C : ℤ) : ℝ) = -(D : ℝ) + (C : ℝ) := by
          simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast]
        rw [hcast_lhs, hcast_rhs] at htrR
        linarith [hexp_id]
      calc
        (Nat.card {x : Total // encodeSig x = ss} : ℝ)
          ≤ (Nat.card (PlanFiber ss) : ℝ) := hcard_le
        _ ≤ (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs} : ℝ) *
              ((lagrangianConstant D) ^ 13 *
                (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
                (Fintype.card K : ℝ) ^
                  containmentExponent D (fun a => planLocalDim a (planOf ss))) := hplan_le
        _ ≤ (Fintype.card K : ℝ) ^ planChoiceExp D (planOf ss) *
              ((lagrangianConstant D) ^ 13 *
                (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
                (Fintype.card K : ℝ) ^
                  containmentExponent D (fun a => planLocalDim a (planOf ss))) :=
            mul_le_mul_of_nonneg_right hxs_le hc_nn
        _ = (lagrangianConstant D) ^ 13 *
              (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
              (Fintype.card K : ℝ) ^
                ((planChoiceExp D (planOf ss) : ℝ) +
                  containmentExponent D (fun a => planLocalDim a (planOf ss))) := by
            rw [← Real.rpow_natCast (Fintype.card K : ℝ), Real.rpow_add hq_pos]; ring
        _ ≤ (lagrangianConstant D) ^ 13 *
              (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
              (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq_ge1 htr_real)
              (mul_nonneg (pow_nonneg (lagrangianConstant_pos D).le _)
                (pow_nonneg (Nat.cast_nonneg _) _))
    · haveI : IsEmpty {x : Total // encodeSig x = ss} := not_nonempty_iff.mp hex
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (lagrangianConstant_pos D).le _)
        (pow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hq_pos.le _)
  -- Step 4: Sum over all `65^(2m)` signature traces and cancel `q^(4m) / 2^m`.
  have htotal_upper :
      (Nat.card Total : ℝ) ≤
        (65 : ℝ) ^ (2 * m) * (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) := by
    have he := Nat.card_congr (Equiv.sigmaFiberEquiv encodeSig)
    rw [← he]
    have hsum := real_card_sigma_le _ hfiber_bound
    have hcard_ss : (Nat.card (Fin es.length → StepSig) : ℝ) = (65 : ℝ) ^ (2 * m) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_stepSig, Fintype.card_fin, hes_len]
      push_cast; rfl
    rw [hcard_ss] at hsum
    linarith
  have hcombined := htotal_lower.trans htotal_upper
  have hq4m_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ (4 * m) := pow_pos hq_pos _
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hsplit : (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) =
      (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) * (Fintype.card K : ℝ) ^ (4 * m) := by
    rw [Real.rpow_add hq_pos, ← Real.rpow_natCast (Fintype.card K : ℝ)]
    push_cast; rfl
  rw [hsplit] at hcombined
  have hdiv :
      (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
        (2 : ℝ) ^ m * (65 : ℝ) ^ (2 * m) * (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
    have hmul :
        (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ (4 * m) ≤
          ((2 : ℝ) ^ m * (65 : ℝ) ^ (2 * m) * (lagrangianConstant D) ^ 13 *
            (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
            (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ))) *
          (Fintype.card K : ℝ) ^ (4 * m) := by
      have := mul_le_mul_of_nonneg_right hcombined h2m_pos.le
      have hsimp :
          ((Nat.card (NonDirectPairProfile ω h) : ℝ) *
            ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m)) * (2 : ℝ) ^ m =
          (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ (4 * m) := by
        field_simp
      rw [hsimp] at this
      linarith
    exact le_of_mul_le_mul_right hmul hq4m_pos
  have hconst_le : (2 : ℝ) ^ m * (65 : ℝ) ^ (2 * m) ≤ bridgeFactor := by
    unfold bridgeFactor
    have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 28 := pow_le_pow_right₀ (by norm_num) hm_le
    have h2 : (65 : ℝ) ^ (2 * m) ≤ (65 : ℝ) ^ 56 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul h1 h2 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
  exact hdiv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le
      (pow_nonneg (lagrangianConstant_pos D).le _))
      (pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hq_pos.le _))

/-- Trivial fallback for any `D ≤ C` (since `-(D : ℝ) + C ≥ 0`). -/
theorem nondirectPairProfile_card_bound_of_le (D : ℕ) (h : Fin 33 → ℕ)
    (C : ℤ) (hDC : (D : ℤ) ≤ C) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hsub : (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 := by
    have hinj := Nat.card_le_card_of_injective
      (fun L : NonDirectPairProfile ω h => L.val.val)
      (fun a b heq => Subtype.ext (Subtype.ext heq))
    rw [Nat.card_fun, Nat.card_fin] at hinj
    exact_mod_cast hinj
  have hcoef : (1 : ℝ) ≤ bridgeFactor * (lagrangianConstant D) ^ 13 := by
    have h1 := one_le_bridgeFactor
    have h2 : (1 : ℝ) ≤ (lagrangianConstant D) ^ 13 := one_le_pow₀ (one_le_lagrangianConstant D)
    nlinarith
  have hexp : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) :=
    Real.one_le_rpow hq_ge1 (by
      have : (D : ℝ) ≤ (C : ℝ) := by exact_mod_cast hDC
      linarith)
  calc
    (Nat.card (NonDirectPairProfile ω h) : ℝ)
      ≤ (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 := hsub
    _ = 1 * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * 1 := by ring
    _ ≤ bridgeFactor * (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg (Nat.cast_nonneg _) _))
          hexp (by norm_num)
          (mul_nonneg (le_trans (by norm_num) hcoef) (pow_nonneg (Nat.cast_nonneg _) _))

/-- **Parametric Residual-to-Count Bridge.**
For any `C : ℕ`, if every placed basis satisfies `R ≤ C * d`, then `NonDirectPairProfile ω h`
obeys the `Spans.lean` cardinality bound with exponent `-(D : ℝ) + C` for ALL `D : ℕ`. -/
theorem nondirectPairProfile_card_bound_of_residual_bound
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (C : ℕ)
    (hR : ∀ (basis : Sidorenko.Pair → Option (E × E)),
      -2 * (Sidorenko.placedActiveCount basis : ℤ) +
          ((Sidorenko.termsAfter K [] (Sidorenko.placed basis)).map
            Sidorenko.Term.residual).sum ≤
        (C : ℤ) * ((((Sidorenko.stepsAfter K [] (Sidorenko.placed basis)).map
            fun s => s.kind.singleBit).sum : ℤ) +
          2 * ((Sidorenko.searchOrder.map
            (Sidorenko.placedBothCount (K := K) basis)).sum : ℤ))) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
  by_cases hDC : D ≤ C
  · exact nondirectPairProfile_card_bound_of_le ω D h C (by exact_mod_cast hDC)
  · refine nondirectPairProfile_card_bound_of_transfer ω h2 ha hω D hD h hh hsupp C ?_
    intro basis m d R hm hd
    have hRb := hR basis
    change R ≤ (C : ℤ) * d at hRb
    have hmul : (-(D : ℤ) + (C : ℤ)) * d ≤ -(D : ℤ) + (C : ℤ) := by
      have hneg : -(D : ℤ) + (C : ℤ) ≤ 0 := by omega
      nlinarith
    linarith

/-- **Main Result (C = 28, all `D : ℕ`).**
Connects `Sidorenko.placed_residual_constant_28` (`R ≤ 28·d`) directly to `Spans.lean`'s
`NonDirectPairProfile` cardinality bound, improving the exponent from `1575` to `28`. -/
theorem nondirectPairProfile_card_bound_28
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + 28) := by
  simpa using nondirectPairProfile_card_bound_of_residual_bound ω h2 ha hω D hD h hh hsupp 28
    (fun basis => Sidorenko.placed_residual_constant_28 (K := K) basis)

/-- **Offset-Refined Result (C = 20, all `D ≥ 28`).**
Combines `Sidorenko.placed_nondirect_exponent_transfer_24` (`R ≤ 28·d - 4 → -D·d + R ≤ -D + 24`)
with the exact `GL₂(𝔽_q)` basis normalization savings `-2·m ≤ -4` (since `¬ iSupIndep` forces
`m ≥ 2`). -/
theorem nondirectPairProfile_card_bound_20_of_ge_28
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E) (hD28 : 28 ≤ D)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + 20) := by
  simpa using nondirectPairProfile_card_bound_of_transfer ω h2 ha hω D hD h hh hsupp 20
    (fun basis hm hd => by
      have ht := Sidorenko.placed_nondirect_exponent_transfer_24 (K := K) basis (D : ℤ)
        (by exact_mod_cast hD28) hd
      linarith)

/-- **Offset-Refined Result (C = 13, all `D ≥ 29`).**
Combines `Sidorenko.placed_nondirect_exponent_transfer_29_17`
(`R ≤ 29·d - 12 → -D·d + R ≤ -D + 17`) with `-2·m ≤ -4`. -/
theorem nondirectPairProfile_card_bound_13_of_ge_29
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E) (hD29 : 29 ≤ D)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + 13) := by
  simpa using nondirectPairProfile_card_bound_of_transfer ω h2 ha hω D hD h hh hsupp 13
    (fun basis hm hd => by
      have ht := Sidorenko.placed_nondirect_exponent_transfer_29_17 (K := K) basis (D : ℤ)
        (by exact_mod_cast hD29) hd
      linarith)

end MainBridge

/-! ## Section 7: Tail-gain corollaries on the 28 separation-1 supported pairs -/

/-- On profiles supported on the 28 separation-1 pairs with `h e ∈ {0, 2}`,
`S = ∑ e, triangular (h e) ≤ 28 * 3 = 84`, so the `Tail.lean` gain `(2/3) * S` is at most
`56` (down from OpenAI's `66`). -/
theorem supported_triangular_sum_le (h : Fin 33 → ℕ)
    (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) :
    (∑ e : Fin 33, triangular (h e)) ≤ 84 := by
  have hterm (e : Fin 33) : triangular (h e) ≤ if separationCount e = 1 then (3 : ℝ) else 0 := by
    by_cases hs : separationCount e = 1
    · simp only [hs, ite_true]
      rcases hh e with he | he <;> norm_num [he, triangular]
    · simp only [hs, ite_false]
      have he0 : h e = 0 := (hsupp e).resolve_left hs
      norm_num [he0, triangular]
  calc
    (∑ e : Fin 33, triangular (h e))
      ≤ ∑ e : Fin 33, if separationCount e = 1 then (3 : ℝ) else 0 :=
          Finset.sum_le_sum fun e _ => hterm e
    _ = 3 * ((Finset.univ.filter fun e : Fin 33 => separationCount e = 1).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = 84 := by
          have hcard : (Finset.univ.filter fun e : Fin 33 => separationCount e = 1).card = 28 := by
            decide
          rw [hcard]; norm_num

private theorem residual_gain_bound_supported_generic
    (q N A B D C S G : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hN : N ≤ A * q ^ (-S) + B * q ^ (-D + C)) (hg : G = (2 / 3 : ℝ) * S) (hS : S ≤ 84) :
    N * q ^ G ≤ A * q ^ (-S / 3) + B * q ^ (-D + (C + 56)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [hg]
  have he : -D + C + (2 / 3 : ℝ) * S ≤ -D + (C + 56) := by linarith
  calc
    N * q ^ ((2 / 3 : ℝ) * S)
      ≤ (A * q ^ (-S) + B * q ^ (-D + C)) * q ^ ((2 / 3 : ℝ) * S) :=
          mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hq0.le _)
    _ = A * q ^ (-S / 3) + B * q ^ (-D + C + (2 / 3 : ℝ) * S) := by
          rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hq0, ← Real.rpow_add hq0,
            show -S + (2 / 3 : ℝ) * S = -S / 3 by ring]
    _ ≤ A * q ^ (-S / 3) + B * q ^ (-D + (C + 56)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq he) hB)

/-- Tail-gain corollary for `C = 28`: `28 + 56 = 84` (vs OpenAI's `1575 + 66 = 1641`). -/
theorem residual_gain_bound_supported_28
    (q N A B D : ℝ) (h : Fin 33 → ℕ)
    (hh : ∀ e, h e = 0 ∨ h e = 2) (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hN : N ≤ A * q ^ (-(∑ e : Fin 33, triangular (h e))) + B * q ^ (-D + 28)) :
    N * q ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
      A * q ^ (-(∑ e : Fin 33, triangular (h e)) / 3) + B * q ^ (-D + 84) := by
  have := residual_gain_bound_supported_generic q N A B D 28
    (∑ e : Fin 33, triangular (h e)) _ hq hB hN rfl (supported_triangular_sum_le h hh hsupp)
  norm_num at this ⊢; exact this

/-- Tail-gain corollary for `C = 20` (`D ≥ 28`): `20 + 56 = 76` (vs `1641`). -/
theorem residual_gain_bound_supported_20
    (q N A B D : ℝ) (h : Fin 33 → ℕ)
    (hh : ∀ e, h e = 0 ∨ h e = 2) (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hN : N ≤ A * q ^ (-(∑ e : Fin 33, triangular (h e))) + B * q ^ (-D + 20)) :
    N * q ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
      A * q ^ (-(∑ e : Fin 33, triangular (h e)) / 3) + B * q ^ (-D + 76) := by
  have := residual_gain_bound_supported_generic q N A B D 20
    (∑ e : Fin 33, triangular (h e)) _ hq hB hN rfl (supported_triangular_sum_le h hh hsupp)
  norm_num at this ⊢; exact this

/-- Tail-gain corollary for `C = 13` (`D ≥ 29`): `13 + 56 = 69` (vs `1641`). -/
theorem residual_gain_bound_supported_13
    (q N A B D : ℝ) (h : Fin 33 → ℕ)
    (hh : ∀ e, h e = 0 ∨ h e = 2) (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hN : N ≤ A * q ^ (-(∑ e : Fin 33, triangular (h e))) + B * q ^ (-D + 13)) :
    N * q ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
      A * q ^ (-(∑ e : Fin 33, triangular (h e)) / 3) + B * q ^ (-D + 69) := by
  have := residual_gain_bound_supported_generic q N A B D 13
    (∑ e : Fin 33, triangular (h e)) _ hq hB hN rfl (supported_triangular_sum_le h hh hsupp)
  norm_num at this ⊢; exact this

end SidorenkoSpansBridge
