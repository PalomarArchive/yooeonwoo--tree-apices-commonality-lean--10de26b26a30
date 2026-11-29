module

public import TreeApicesCommonality.ForestLaw
public import TreeApicesCommonality.Goodman
import Mathlib.Tactic

@[expose] public section

/-!
# Triangle-projected book distribution

Choose a uniform ordered triangle and draw `k` third vertices independently
conditional on the first two. Every page then has the same uniform triangle
distribution. Its edge and path projections bound the residual entropy terms.
-/

namespace TreeApicesCommonality

open Finset
open scoped Classical

namespace Law

variable {A U V : Type*} [Fintype A] [Fintype U] [Fintype V]

/-- A random homomorphism supported on adjacency-preserving maps has entropy
at most the logarithm of their count. -/
theorem ent_le_log_hom (p : Law A) (H : SimpleGraph U) (G : SimpleGraph V)
    (f : A → (U → V)) (hi : f.Injective)
    (hs : ∀ a, 0 < p.mass a → ∀ u v, H.Adj u v → G.Adj (f a u) (f a v)) :
    p.ent ≤ Real.log (homCount H G) := by
  classical
  let S := univ.filter (fun x : U → V => ∀ u v, H.Adj u v → G.Adj (x u) (x v))
  have he : S.card = homCount H G := by simp [S, homCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← he, ← p.ent_map_injective f hi]
  apply (p.map f).ent_le_log_card
  intro b hb
  obtain ⟨a,rfl,ha⟩ := (p.map_mass_pos_iff f b).mp (lt_of_le_of_ne ((p.map f).nonneg _) (Ne.symm hb))
  exact mem_filter.mpr ⟨mem_univ _,hs a ha⟩

theorem mass_invariant (p : Law A) (f : A → A) (hf : Function.Involutive f)
    (h : ∀ a, p.mass (f a) = p.mass a) : p.map f = p := by
  apply ext_mass
  intro a
  conv_lhs => rw [← hf a]
  rw [p.map_inj_mass f hf.injective, h]

end Law

private abbrev Triple (V : Type*) := (V × V) × V

private def triangleMap {V : Type*} : Triple V ≃ (Fin 3 → V) where
  toFun t := ![t.1.1,t.1.2,t.2]
  invFun f := ((f 0,f 1),f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private def flipXY {V : Type*} (t : Triple V) : Triple V := ((t.1.2,t.1.1),t.2)
private def flipYZ {V : Type*} (t : Triple V) : Triple V := ((t.1.1,t.2),t.1.2)

private def ok {V : Type*} (G : SimpleGraph V) (t : Triple V) : Prop :=
  G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.2 t.2 ∧ G.Adj t.2 t.1.1

private noncomputable def triangles {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Triple V) :=
  univ.filter (ok G)

private theorem triangles_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (triangles G).card = homCount K3 G := by
  classical
  let e : {t : Triple V // ok G t} ≃ {f : Fin 3 → V // ∀ i j, K3.Adj i j → G.Adj (f i) (f j)} :=
    triangleMap.subtypeEquiv (fun t => (hom_K3_iff G (triangleMap t)).symm)
  simpa [triangles, homCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using Fintype.card_congr e

private theorem uniform_ok {V : Type*} [Fintype V] (G : SimpleGraph V) (h : (triangles G).Nonempty)
    (t : Triple V) (ht : 0 < (Law.uniform (triangles G) h).mass t) : ok G t := by
  by_contra hf
  simp [Law.uniform, triangles, hf] at ht

/-- The book law, its support, and the three entropy bounds used by the forest inequality. -/
theorem book_witness {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (htri : 0 < homCount K3 G) :
    ∃ (j : Law (((Fin k → V) × V) × V)) (E X : ℝ),
      j.map swapEnds = j ∧
      (∀ z, 0 < j.mass z → G.Adj z.1.2 z.2) ∧
      (∀ z, 0 < (j.map Prod.fst).mass z → ∀ i, G.Adj z.2 (z.1 i)) ∧
      j.ent = (k : ℝ) * Real.log (homCount K3 G) - (k - 1 : ℝ) * E ∧
      (j.map Prod.fst).ent ≤ (k : ℝ) * E - (k - 1 : ℝ) * X ∧
      E ≤ Real.log (homCount K2 G) ∧ 2 * E - X ≤ Real.log (homCount P2 G) := by
  classical
  have hn : (triangles G).Nonempty := card_pos.mp (triangles_card G ▸ htri)
  let tri := Law.uniform (triangles G) hn
  let xy := tri.map Prod.fst
  let x := xy.map Prod.fst
  have triEnt : tri.ent = Real.log (homCount K3 G) := by rw [← triangles_card G]; exact Law.ent_uniform _ _
  have sx (z : Triple V) : tri.mass (flipXY z) = tri.mass z := by
    have hh : ok G (flipXY z) ↔ ok G z := by
      simp only [ok, flipXY]; grind [SimpleGraph.adj_comm]
    simp [tri, Law.uniform, triangles, hh]
  have sy (z : Triple V) : tri.mass (flipYZ z) = tri.mass z := by
    have hh : ok G (flipYZ z) ↔ ok G z := by
      simp only [ok, flipYZ]; grind [SimpleGraph.adj_comm]
    simp [tri, Law.uniform, triangles, hh]
  have tx := tri.mass_invariant flipXY (fun _ => rfl) sx
  have ty := tri.mass_invariant flipYZ (fun _ => rfl) sy
  have hxy (e : V × V) : xy.mass e.swap = xy.mass e := by
    have hm : xy.map Prod.swap = xy := (tri.map_map Prod.fst Prod.swap).trans (Law.after tx Prod.fst)
    have hh := xy.map_inj_mass Prod.swap Prod.swap_injective e
    rwa [hm] at hh
  have xz : tri.map (fun t => (t.1.1,t.2)) = xy := Law.after ty Prod.fst
  have adj (e : V × V) (he : 0 < xy.mass e) : G.Adj e.1 e.2 := by
    obtain ⟨z,rfl,hz⟩ := (tri.map_mass_pos_iff Prod.fst e).mp he
    exact (uniform_ok G hn z hz).1
  let pages (_ : Fin k) := tri
  let b := Law.family xy pages (fun _ => rfl)
  let rep (t : (V × V) × (Fin k → V)) : ((Fin k → V) × V) × V := ((t.2,t.1.1),t.1.2)
  have ri : rep.Injective := fun t u he => congrArg (fun z => ((z.1.2,z.2),z.1.1)) he
  let j := b.map rep
  let flip (t : (V × V) × (Fin k → V)) := (t.1.swap,t.2)
  have bf : b.map flip = b := by
    apply b.mass_invariant flip (fun _ => rfl)
    rintro ⟨e,zz⟩
    change xy.mass e.swap * (∏ i, tri.row e.swap (zz i)) = xy.mass e * ∏ i, tri.row e (zz i)
    rw [hxy]
    congr 1
    apply prod_congr rfl
    intro i _
    exact congrArg₂ (· / ·) (sx (e,zz i)) (hxy e)
  have hpage (i : Fin k) : b.map (fun t => (t.1,t.2 i)) = tri := Law.family_coord _ _ _ i
  have hbase : b.map Prod.fst = xy := Law.family_fst _ _ _
  let star := b.map (fun t => (t.1.1,t.2))
  have hmstar : star.map Prod.swap = j.map Prod.fst := by simp [star,j,rep]
  have hstarEnt : (j.map Prod.fst).ent = star.ent := by
    rw [← hmstar, Law.ent_map_injective _ _ Prod.swap_injective]
  refine ⟨j,xy.ent,x.ent,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (b.map_map rep swapEnds).trans (Law.after bf rep)
  · intro z hz
    obtain ⟨t,rfl,ht⟩ := (b.map_mass_pos_iff rep z).mp hz
    apply adj t.1
    exact hbase ▸ b.map_pos Prod.fst ht.ne'
  · intro z hz i
    have hh : (j.map Prod.fst).map (fun z => (z.2,z.1 i)) = xy := by
      simp only [j, Law.map_map]
      exact (Law.after (hpage i) (fun t => (t.1.1,t.2))).trans xz
    exact adj _ (hh ▸ (j.map Prod.fst).map_pos _ hz.ne')
  · rw [Law.ent_map_injective b rep ri, Law.family_ent]
    simp only [pages, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, triEnt]
    ring
  · rw [hstarEnt]
    have hh := Law.ent_le_family star
    have hfst : star.map Prod.fst = x := (b.map_map (fun t => (t.1.1,t.2)) _).trans (Law.after hbase Prod.fst)
    have hcoord (i : Fin k) : star.map (fun t => (t.1,t.2 i)) = xy :=
      (b.map_map (fun t => (t.1.1,t.2)) _).trans ((Law.after (hpage i) (fun t => (t.1.1,t.2))).trans xz)
    simp only [hfst,hcoord,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    linarith
  · let enc (e : V × V) : Fin 2 → V := ![e.1,e.2]
    apply xy.ent_le_log_hom K2 G enc (fun u v h => Prod.ext (congrFun h 0) (congrFun h 1))
    intro e he i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact adj e he | exact (adj e he).symm | exact False.elim (hij.ne rfl)
  · let path := xy.glue Prod.fst xy rfl
    have hleft := Law.glue_fst xy Prod.fst xy rfl
    have hright := Law.glue_pair xy Prod.fst xy rfl
    let enc (z : (V × V) × V) : Fin 3 → V := ![z.1.2,z.1.1,z.2]
    have hi : enc.Injective := fun z w he =>
      congrArg (fun t : Fin 3 → V => ((t 1,t 0),t 2)) he
    have h := path.ent_le_log_hom P2 G enc hi (fun z hz => (hom_P2_iff G _).mpr
      ⟨(adj _ (hleft ▸ path.map_pos Prod.fst hz.ne')).symm,
       adj _ (hright ▸ path.map_pos _ hz.ne')⟩)
    rw [Law.ent_glue] at h
    dsimp only [x]
    linarith

end TreeApicesCommonality
