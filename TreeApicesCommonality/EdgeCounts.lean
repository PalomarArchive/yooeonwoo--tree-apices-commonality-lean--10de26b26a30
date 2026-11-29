module

public import TreeApicesCommonality.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

@[expose] public section

/-!
# Edges and connected components

The components partition the vertex set, and a component contains all the neighbours
of each of its vertices. The degree-sum formula then counts edges component by component.
-/

namespace TreeApicesCommonality

open Finset SimpleGraph
open scoped Classical

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The component partition recovers the full vertex type. -/
def componentVerts (F : SimpleGraph U) : (Σ c : F.ConnectedComponent, (c : Type _)) ≃ U :=
  Equiv.sigmaFiberEquiv F.connectedComponentMk

/-- Summing the sizes of the components counts every vertex exactly once. -/
theorem sum_component_cards (F : SimpleGraph U) [DecidableRel F.Adj] :
    ∑ c : F.ConnectedComponent, Fintype.card (c : Type _) = Fintype.card U := by
  classical
  rw [← Fintype.card_sigma, Fintype.card_congr (componentVerts F)]

/-- An acyclic graph has one fewer edge than vertex per component. -/
theorem forest_euler (F : SimpleGraph U) [DecidableRel F.Adj] (h : F.IsAcyclic) :
    F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card U := by
  classical
  have deg (c : F.ConnectedComponent) (v : c) : c.toSimpleGraph.degree v = F.degree v.val := by
    have hh : F.neighborSet v.val ⊆ c.supp := fun w hw =>
      (c.mem_supp_congr_adj hw).mp v.property
    have hd := degree_induce_of_neighborSet_subset (G := F) (s := c.supp) (v := v) hh
    simp only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hd ⊢
    exact hd
  have hc (c : F.ConnectedComponent) : (∑ v : c, F.degree v.val) + 2 = 2 * Fintype.card c := by
    simp_rw [← deg c]
    rw [c.toSimpleGraph.sum_degrees_eq_twice_card_edges]
    have he := (h.isTree_connectedComponent c).card_edgeFinset
    omega
  have hsum := sum_congr (s₁ := (univ : Finset F.ConnectedComponent)) rfl (fun c _ => hc c)
  simp only [sum_add_distrib, ← mul_sum, sum_component_cards, sum_const, card_univ,
    smul_eq_mul] at hsum
  have he := (componentVerts F).sum_comp (fun u => F.degree u)
  rw [Fintype.sum_sigma] at he
  change (∑ c : F.ConnectedComponent, ∑ v : c, F.degree v.val) = _ at he
  rw [he, F.sum_degrees_eq_twice_card_edges] at hsum
  omega

omit [DecidableEq U] in
/-- Adding `k` apices creates one new edge per original vertex and apex pair. -/
theorem apex_edges (F : SimpleGraph U) [DecidableRel F.Adj] (k : ℕ) :
    (apexGraph F k).edgeFinset.card = F.edgeFinset.card + Fintype.card U * k := by
  classical
  let H := apexGraph F k
  have dl (u : U) : H.degree (.inl u) = F.degree u + k := by
    let e : H.neighborSet (.inl u) ≃ (F.neighborSet u ⊕ Fin k) := {
      toFun := fun x => match x with
        | ⟨.inl v,h⟩ => .inl ⟨v,h⟩
        | ⟨.inr i,_⟩ => .inr i
      invFun := fun x => match x with
        | .inl v => ⟨.inl v.val,v.property⟩
        | .inr i => ⟨.inr i,trivial⟩
      left_inv := by rintro ⟨v | i,h⟩ <;> rfl
      right_inv := by rintro (v | i) <;> rfl }
    simpa only [Fintype.card_sum, Fintype.card_fin, card_neighborSet_eq_degree]
      using Fintype.card_congr e
  have dr (i : Fin k) : H.degree (.inr i) = Fintype.card U := by
    let e : H.neighborSet (.inr i) ≃ U := {
      toFun := fun x => match x with
        | ⟨.inl u,_⟩ => u
        | ⟨.inr _,h⟩ => False.elim h
      invFun := fun u => ⟨.inl u,trivial⟩
      left_inv := by rintro ⟨u | l,h⟩; rfl; exact False.elim h
      right_inv := fun _ => rfl }
    simpa only [card_neighborSet_eq_degree] using Fintype.card_congr e
  have he := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at he
  simp only [dl, dr, sum_add_distrib, F.sum_degrees_eq_twice_card_edges, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at he
  change H.edgeFinset.card = _
  nlinarith only [he]

end TreeApicesCommonality
