module

public import TreeApicesCommonality.FiniteCounts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# The one-vertex tree

The image of the centre determines a neighbourhood in which the `k` leaves can
be chosen independently. Convexity bounds the sum of the two degree moments.
-/

namespace TreeApicesCommonality

open Filter Finset SimpleGraph
open scoped Classical Topology

private theorem star_edges {U : Type*} [Fintype U] [Unique U] [DecidableEq U]
    (T : SimpleGraph U) (k : ℕ) : (apexGraph T k).edgeFinset.card = k := by
  classical
  let edge (i : Fin k) : Sym2 (U ⊕ Fin k) := s(Sum.inl default, Sum.inr i)
  have hi : edge.Injective := by
    intro i j h
    simpa [edge, Sym2.eq_iff] using h
  have he : (apexGraph T k).edgeFinset = univ.image edge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet]
      cases u with
      | inl u =>
        cases v with
        | inl v => simp [apexGraph, edge, Subsingleton.elim u v]
        | inr j => simp [apexGraph, edge, Subsingleton.elim u default]
      | inr i =>
        cases v with
        | inl v => simp [apexGraph, edge, Subsingleton.elim v default]
        | inr j => simp [apexGraph, edge]
  rw [he, card_image_of_injective _ hi]
  simp

private theorem star_count {U V : Type*} [Fintype U] [Unique U] [Fintype V]
    (T : SimpleGraph U) (k : ℕ) (G : SimpleGraph V) :
    homCount (apexGraph T k) G = ∑ v, G.degree v ^ k := by
  classical
  let P (f : (U ⊕ Fin k) → V) := ∀ u v, (apexGraph T k).Adj u v → G.Adj (f u) (f v)
  let e : {f // P f} ≃ Σ v, Fin k → G.neighborSet v := {
    toFun := fun f => ⟨f.val (.inl default), fun i => ⟨f.val (.inr i), f.property _ _ trivial⟩⟩
    invFun := fun ⟨v, g⟩ => ⟨Sum.elim (fun _ => v) (fun i => (g i).val), by
      rintro (u | i) (w | j) h
      · exact False.elim (T.irrefl (Subsingleton.elim w u ▸ h : T.Adj u u))
      · exact (g j).property
      · exact (g i).property.symm
      · exact False.elim h⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext x
      cases x with
      | inl u => cases Subsingleton.elim u default; rfl
      | inr i => rfl
    right_inv := by rintro ⟨v, g⟩; rfl }
  change Nat.card {f // P f} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [G.card_neighborSet_eq_degree]

/-- Every apex extension of a one-vertex graph is common. -/
theorem singleton_apex_common {U : Type*} [Fintype U] [DecidableEq U] [Unique U]
    (T : SimpleGraph U) (k : ℕ) (hk : 1 ≤ k) : IsCommon (apexGraph T k) := by
  classical
  apply common_of_homDensity
  rw [star_edges]
  let α := (2 : ℝ) ^ (1 - (k : ℤ))
  have hα : α * (2 : ℝ) ^ (k - 1) = 1 := by
    dsimp [α]
    rw [← zpow_natCast (2 : ℝ) (k - 1), ← zpow_add₀ (by norm_num), Nat.cast_sub hk]
    simp
  have hlim : Tendsto (fun N : ℕ => α * (1 - 1 / (N : ℝ)) ^ k) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat).pow k)
  intro δ hδ
  filter_upwards [hlim.eventually (lt_mem_nhds (show α - δ < α by linarith)),
    eventually_ge_atTop 1] with N hrat hN
  intro G
  have hpoint (v : Fin N) : α * ((N : ℝ) - 1) ^ k ≤
      (G.degree v : ℝ) ^ k + (Gᶜ.degree v : ℝ) ^ k := by
    have hv := G.degree_lt_card_verts v
    have he : G.degree v + Gᶜ.degree v = N - 1 := by
      rw [degree_compl]
      simp only [Fintype.card_fin] at *
      omega
    have he' : (G.degree v : ℝ) + (Gᶜ.degree v : ℝ) = (N : ℝ) - 1 := by
      simpa [Nat.cast_sub hN] using congrArg (fun z : ℕ => (z : ℝ)) he
    have hpow := add_pow_le (show 0 ≤ (G.degree v : ℝ) by positivity)
      (show 0 ≤ (Gᶜ.degree v : ℝ) by positivity) k
    rw [he'] at hpow
    have ha : 0 ≤ α := by dsimp [α]; positivity
    have hmul := mul_le_mul_of_nonneg_left hpow ha
    rwa [← mul_assoc, hα, one_mul] at hmul
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun v _ => hpoint v)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib] at hsum
  have hp : 0 < (N : ℝ) := by positivity
  change α - δ < α * (1 - 1 / (N : ℝ)) ^ k at hrat
  apply hrat.le.trans
  simp only [homDensity, star_count, Nat.cast_sum, Nat.cast_pow, Fintype.card_fin,
    Fintype.card_sum, Fintype.card_unique, ← add_div]
  rw [le_div_iff₀ (by positivity)]
  convert! hsum using 1
  rw [show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / N by field_simp, div_pow, pow_add, pow_one]
  field_simp
  all_goals
    congr
    funext v
    simp only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]

/-- For a tree with at least two vertices the forest theorem applies with one component.
The one-vertex case follows from the degree moment estimate. -/
theorem tree_common_of_forest_case {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) (k : ℕ) (hk : 1 ≤ k)
    (hforest : T.IsAcyclic → 1 ≤ Fintype.card T.ConnectedComponent →
      2 * Fintype.card T.ConnectedComponent ≤ Fintype.card U → IsCommon (apexGraph T k)) :
    IsCommon (apexGraph T k) := by
  classical
  let : Nonempty U := hT.connected.nonempty
  by_cases hn : Fintype.card U ≤ 1
  · let : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hn
    let : Unique U := uniqueOfSubsingleton (Classical.arbitrary U)
    exact singleton_apex_common T k hk
  · let : Subsingleton T.ConnectedComponent := hT.connected.preconnected.subsingleton_connectedComponent
    let : Unique T.ConnectedComponent := uniqueOfSubsingleton (T.connectedComponentMk (Classical.arbitrary U))
    have hq : Fintype.card T.ConnectedComponent = 1 := Fintype.card_unique
    exact hforest hT.isAcyclic (by omega) (by omega)

end TreeApicesCommonality
