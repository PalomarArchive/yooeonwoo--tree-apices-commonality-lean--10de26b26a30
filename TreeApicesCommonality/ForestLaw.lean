module

public import TreeApicesCommonality.ConditionalProduct
public import TreeApicesCommonality.EdgeCounts
import Mathlib.Tactic

@[expose] public section

/-!
# Sampling vertex labels along a forest

Removing a leaf reduces a tree to a smaller tree. Gluing its conditional label
to its unique neighbour gives the same prescribed law at every vertex and
oriented edge. The components of a forest share the anchor and are otherwise
conditionally independent.
-/

namespace TreeApicesCommonality

open Finset SimpleGraph
open scoped Classical

namespace Law

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem after {p : Law A} {q : Law B} {f : A → B} (hf : p.map f = q) (g : B → C) :
    p.map (fun a => g (f a)) = q.map g := by rw [← map_map, hf]

end Law

variable {B V : Type*} [Fintype B] [Fintype V]

/-- Evaluate a labelled vertex together with the shared anchor. -/
def sampleVertex {U : Type*} (u : U) (t : B × (U → V)) : B × V := (t.1,t.2 u)

/-- Evaluate an oriented edge together with the shared anchor. -/
def sampleEdge {U : Type*} (u v : U) (t : B × (U → V)) : (B × V) × V := ((t.1,t.2 u),t.2 v)

def swapEnds (t : (B × V) × V) : (B × V) × V := ((t.1.1,t.2),t.1.2)

private theorem tree_law {U : Type*} [Fintype U] [DecidableEq U] (T : SimpleGraph U)
    (ht : T.IsTree) (j : Law ((B × V) × V)) (hsymm : j.map swapEnds = j) :
    ∃ r : Law (B × (U → V)),
      (∀ u, r.map (sampleVertex u) = j.map Prod.fst) ∧
      (∀ u v, T.Adj u v → r.map (sampleEdge u v) = j) ∧
      r.ent = (j.map Prod.fst).ent + (Fintype.card U - 1 : ℝ) * (j.ent - (j.map Prod.fst).ent) := by
  classical
  let : Nonempty U := ht.connected.nonempty
  let p := j.map Prod.fst
  rcases subsingleton_or_nontrivial U with hU | hU
  · let : Unique U := uniqueOfSubsingleton (Classical.arbitrary U)
    let g (s : B × V) : B × (U → V) := (s.1,fun _ => s.2)
    have hi : g.Injective := by
      intro s t h
      exact congrArg (sampleVertex default) h
    refine ⟨p.map g, fun u => ?_, fun u v huv => ?_, ?_⟩
    · exact (p.map_map g (sampleVertex u)).trans p.map_id
    · exact False.elim (T.irrefl (Subsingleton.elim v u ▸ huv))
    · rw [Law.ent_map_injective p g hi]
      simp [p]
  · obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, hw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let S : Set U := {v}ᶜ
    have hs : (T.induce S).IsTree :=
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv, ht.isAcyclic.induce S⟩
    have hcard : Fintype.card S + 1 = Fintype.card U := by
      have he : Fintype.card S = Fintype.card U - 1 := by
        change Fintype.card {u : U // u ≠ v} = _
        simp [Fintype.card_subtype_compl]
      have := Fintype.card_pos (α := U)
      omega
    obtain ⟨r, hr, he, hent⟩ := tree_law (T.induce S) hs j hsymm
    let w' : S := ⟨w, hw.ne.symm⟩
    let t := r.glue (sampleVertex w') j (hr w')
    let ins (z : (B × (S → V)) × V) : B × (U → V) :=
      (z.1.1,fun u => if h : u = v then z.2 else z.1.2 ⟨u,h⟩)
    have ins_ext : ins.Injective := by
      rintro ⟨⟨a,f⟩,y⟩ ⟨⟨a',f'⟩,y'⟩ h
      have ha := congrArg Prod.fst h
      have hy := congrArg (fun s : B × (U → V) => s.2 v) h
      have hf (u : S) := congrArg (fun s : B × (U → V) => s.2 u.val) h
      have hff : f = f' := funext fun u => by simpa [ins, (show u.val ≠ v from u.property)] using hf u
      simp [ins] at hy ha
      simp [ha, hy, hff]
    have hold := Law.glue_fst r (sampleVertex w') j (hr w')
    have hnew := Law.glue_pair r (sampleVertex w') j (hr w')
    have hchild : (t.map ins).map (sampleEdge w v) = j := by
      rw [Law.map_map]
      simpa [ins, sampleEdge, sampleVertex, w', hw.ne.symm, t] using hnew
    refine ⟨t.map ins, fun u => ?_, fun u u' hu => ?_, ?_⟩
    · by_cases h : u = v
      · subst u
        have h := Law.after hchild (fun z => (z.1.1,z.2))
        exact h.trans ((Law.after hsymm Prod.fst))
      · rw [Law.map_map]
        simpa [sampleVertex, ins, h, t] using (Law.after hold (sampleVertex (⟨u,h⟩ : S))).trans (hr _)
    · by_cases h : u = v
      · subst u
        have h' := huniq u' hu
        subst u'
        exact (Law.after hchild swapEnds).trans hsymm
      · by_cases h' : u' = v
        · subst u'
          have heq := huniq u hu.symm
          subst u
          exact hchild
        · rw [Law.map_map]
          simpa [sampleEdge, ins, h, h', t] using
            (Law.after hold (sampleEdge (⟨u,h⟩ : S) (⟨u',h'⟩ : S))).trans (he _ _ hu)
    · rw [Law.ent_map_injective _ _ ins_ext, Law.ent_glue, hr, hent]
      have hh : (Fintype.card S : ℝ) + 1 = Fintype.card U := by exact_mod_cast hcard
      rw [← hh]
      ring
termination_by Fintype.card U
decreasing_by
  exact Fintype.card_subtype_lt (x := v) (by simp)

/-- Forest gluing with the full edge and vertex marginals, including isolated vertices. -/
theorem forest_law {U : Type*} [Fintype U] [DecidableEq U] (F : SimpleGraph U)
    [DecidableRel F.Adj] (hF : F.IsAcyclic) (j : Law ((B × V) × V))
    (hsymm : j.map swapEnds = j) :
    ∃ r : Law (B × (U → V)),
      (∀ u, r.map (sampleVertex u) = j.map Prod.fst) ∧
      (∀ u v, F.Adj u v → r.map (sampleEdge u v) = j) ∧
      r.ent = (Fintype.card U - Fintype.card F.ConnectedComponent : ℝ) * j.ent -
        (Fintype.card U - 2 * Fintype.card F.ConnectedComponent : ℝ) * (j.map Prod.fst).ent -
        (Fintype.card F.ConnectedComponent - 1 : ℝ) * (j.map (fun x => x.1.1)).ent := by
  classical
  let p := j.map Prod.fst
  let a := p.map Prod.fst
  choose d hdv hde hdh using fun c : F.ConnectedComponent =>
    tree_law c.toSimpleGraph (hF.isTree_connectedComponent c) j hsymm
  have hm (c : F.ConnectedComponent) : (d c).map Prod.fst = a := by
    obtain ⟨u,hu⟩ := c.nonempty_supp
    exact Law.after (hdv c ⟨u,hu⟩) Prod.fst
  let coll := Law.family a d hm
  let flatten (s : B × ((c : F.ConnectedComponent) → (c → V))) : B × (U → V) :=
    (s.1, fun u => s.2 (F.connectedComponentMk u) ⟨u,rfl⟩)
  have eval (s : B × ((c : F.ConnectedComponent) → (c → V))) (c : F.ConnectedComponent)
      (u : c) : (flatten s).2 u.val = s.2 c u := by
    obtain ⟨u,hu⟩ := u
    change F.connectedComponentMk u = c at hu
    subst c
    rfl
  have hi : flatten.Injective := by
    intro s t heq
    refine Prod.ext (show s.1 = t.1 from congrArg (fun z : B × (U → V) => z.1) heq) ?_
    funext c u
    simpa only [← eval s c u, ← eval t c u] using congrArg (fun z : B × (U → V) => z.2 u.val) heq
  refine ⟨coll.map flatten, fun u => ?_, fun u v huv => ?_, ?_⟩
  · let c := F.connectedComponentMk u
    let u' : c := ⟨u,rfl⟩
    rw [Law.map_map]
    exact (Law.after (Law.family_coord a d hm c) (sampleVertex u')).trans (hdv c u')
  · let c := F.connectedComponentMk u
    let u' : c := ⟨u,rfl⟩
    let v' : c := ⟨v,(c.mem_supp_congr_adj huv).mp (show u ∈ c.supp from rfl)⟩
    rw [Law.map_map]
    have hh := (Law.after (Law.family_coord a d hm c) (sampleEdge u' v')).trans (hde c u' v' huv)
    convert hh using 2
    funext s
    exact congrArg (fun z => ((s.1,s.2 c u'),z)) (eval s c v')
  · rw [Law.ent_map_injective _ _ hi, Law.family_ent]
    simp only [hdh, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum, sum_component_cards]
    simp only [a,p, Law.map_map]
    ring

end TreeApicesCommonality
