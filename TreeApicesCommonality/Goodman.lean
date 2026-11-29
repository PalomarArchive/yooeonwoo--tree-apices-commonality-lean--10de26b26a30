module

public import TreeApicesCommonality.Defs
import Mathlib.Tactic

@[expose] public section

/-!
# Goodman's identity with diagonal correction

An ordered triple of distinct vertices contributes three monochromatic paths if its
triangle is monochromatic and one otherwise. A triple with exactly two equal
entries still contributes one path. A constant triple contributes none.
-/

namespace TreeApicesCommonality

open Finset
open scoped Classical

private abbrev Triple (V : Type*) := V × V × V

private noncomputable def pathBit {V : Type*} (G : SimpleGraph V) (x y z : V) : ℕ :=
  if G.Adj x y ∧ G.Adj y z then 1 else 0

private noncomputable def triBit {V : Type*} (G : SimpleGraph V) (x y z : V) : ℕ :=
  if G.Adj x y ∧ G.Adj y z ∧ G.Adj z x then 1 else 0

private def tripleEquiv {V : Type*} : (Fin 3 → V) ≃ Triple V where
  toFun f := (f 0, f 1, f 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Testing a path homomorphism only requires its two consecutive edges. -/
theorem hom_P2_iff {V : Type*} (G : SimpleGraph V) (f : Fin 3 → V) :
    (∀ i j, P2.Adj i j → G.Adj (f i) (f j)) ↔ G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) := by
  constructor
  · intro h
    exact ⟨h 0 1 (Or.inl rfl), h 1 2 (Or.inl rfl)⟩
  · rintro ⟨h₁, h₂⟩ i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => h₁ | exact fun _ => h₂ | exact fun _ => h₁.symm | exact fun _ => h₂.symm
      | intro h; norm_num [P2, Fin.isValue] at h

/-- Testing a triangle homomorphism only requires its three oriented edges. -/
theorem hom_K3_iff {V : Type*} (G : SimpleGraph V) (f : Fin 3 → V) :
    (∀ i j, K3.Adj i j → G.Adj (f i) (f j)) ↔
      G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 2) (f 0) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by norm_num [K3]), h 1 2 (by norm_num [K3]), h 2 0 (by norm_num [K3])⟩
  · rintro ⟨h₁, h₂, h₃⟩ i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => h₁ | exact fun _ => h₂ | exact fun _ => h₃
      | exact fun _ => h₁.symm | exact fun _ => h₂.symm | exact fun _ => h₃.symm
      | exact fun h => False.elim (h.ne rfl)

private theorem sum_homs {V : Type*} [Fintype V] (H : SimpleGraph (Fin 3)) (G : SimpleGraph V)
    (T : V → V → V → Prop)
    (h : ∀ f : Fin 3 → V, (∀ i j, H.Adj i j → G.Adj (f i) (f j)) ↔ T (f 0) (f 1) (f 2)) :
    homCount H G = ∑ t : Triple V, if T t.1 t.2.1 t.2.2 then 1 else 0 := by
  classical
  rw [← tripleEquiv.sum_comp (fun t : Triple V => if T t.1 t.2.1 t.2.2 then (1 : ℕ) else 0)]
  change homCount H G = ∑ f : Fin 3 → V, if T (f 0) (f 1) (f 2) then 1 else 0
  simp only [homCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_boole, Nat.cast_id]
  congr 1
  ext f
  simp [h f]

private theorem path_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    homCount P2 G = ∑ t : Triple V, pathBit G t.1 t.2.1 t.2.2 := by
  classical
  rw [sum_homs P2 G (fun x y z => G.Adj x y ∧ G.Adj y z) (hom_P2_iff G)]
  apply Finset.sum_congr rfl
  rintro ⟨x,y,z⟩ _
  by_cases h : G.Adj x y ∧ G.Adj y z <;> simp [pathBit, h]

private theorem tri_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    homCount K3 G = ∑ t : Triple V, triBit G t.1 t.2.1 t.2.2 := by
  classical
  rw [sum_homs K3 G (fun x y z => G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) (hom_K3_iff G)]
  apply Finset.sum_congr rfl
  rintro ⟨x,y,z⟩ _
  by_cases h : G.Adj x y ∧ G.Adj y z ∧ G.Adj z x <;> simp [triBit, h]

private noncomputable def monoPath {V : Type*} (G : SimpleGraph V) (x y z : V) : ℕ :=
  pathBit G x y z + pathBit Gᶜ x y z

private theorem triangle_identity {V : Type*} (G : SimpleGraph V) (x y z : V) :
    2 * (triBit G x y z + triBit Gᶜ x y z) + 1 =
      monoPath G x y z + monoPath G y z x + monoPath G z x y +
        (if x = y ∧ y = z then 1 else 0) := by
  classical
  simp only [triBit, monoPath, pathBit, SimpleGraph.compl_adj]
  rcases eq_or_ne x y with rfl | hxy
  · by_cases h : x = z <;> by_cases a : G.Adj x z <;> simp_all [SimpleGraph.adj_comm, eq_comm]
  rcases eq_or_ne y z with rfl | hyz
  · by_cases a : G.Adj x y <;> simp_all [SimpleGraph.adj_comm, eq_comm]
  rcases eq_or_ne z x with rfl | hzx
  · by_cases a : G.Adj z y <;> simp_all [SimpleGraph.adj_comm, eq_comm]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj y z <;> by_cases c : G.Adj z x <;>
    simp [hxy, hyz, hzx, a, b, c]

private def rotate {V : Type*} : Triple V ≃ Triple V where
  toFun t := (t.2.1, t.2.2, t.1)
  invFun t := (t.2.2, t.1, t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Goodman's exact finite identity for ordered maps, including the constant-triple term. -/
theorem goodman_counts {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * (homCount K3 G + homCount K3 Gᶜ) + Fintype.card V ^ 3 =
      3 * (homCount P2 G + homCount P2 Gᶜ) + Fintype.card V := by
  classical
  let P (t : Triple V) := monoPath G t.1 t.2.1 t.2.2
  have h := Finset.sum_congr (s₁ := (univ : Finset (Triple V))) rfl
    (fun t _ => triangle_identity G t.1 t.2.1 t.2.2)
  have rot := rotate.sum_comp P
  have inv := rotate.symm.sum_comp P
  have hd : (∑ t : Triple V, if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then 1 else 0 : ℕ) =
      Fintype.card V := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ite_and]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd] at h
  change 2 * _ + _ = (∑ t, P t) + (∑ t, P (rotate t)) + (∑ t, P (rotate.symm t)) + _ at h
  rw [rot, inv] at h
  simp only [P, monoPath, Finset.sum_add_distrib, ← path_sum, ← tri_sum, sum_const, card_univ,
    Triple, Fintype.card_prod, smul_eq_mul, mul_one] at h
  nlinarith only [h]

/-- The two leaves of a path are chosen independently in the centre's neighbourhood. -/
theorem path_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    homCount P2 G = ∑ v, G.degree v ^ 2 := by
  classical
  have hb (x y z : V) : pathBit G x y z =
      (if G.Adj y x then 1 else 0) * (if G.Adj y z then 1 else 0) := by
    by_cases hu : G.Adj y x <;> by_cases hv : G.Adj y z <;>
      simp [pathBit, G.adj_comm x y, hu, hv]
  have hd (x : V) : (∑ y : V, if G.Adj x y then 1 else 0 : ℕ) = G.degree x := by
    rw [Finset.sum_boole, Nat.cast_id]
    change _ = (G.neighborFinset x).card
    congr 1
    ext y
    simp
  rw [path_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hb]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [pow_two, ← hd y, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

/-- The two-colour path density is at least half the square of the fraction of
available neighbours at any vertex. -/
theorem goodman_path_lower {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (1 - 1 / (Fintype.card V : ℝ)) ^ 2 / 2 ≤ homDensity P2 G + homDensity P2 Gᶜ := by
  classical
  have hp (x : V) : (Fintype.card V : ℝ) - 1 = (G.degree x : ℝ) + (Gᶜ.degree x : ℝ) := by
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    have hd := G.degree_lt_card_verts x
    rw [SimpleGraph.degree_compl, Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
    ring
  have hv (x : V) : ((Fintype.card V : ℝ) - 1) ^ 2 ≤
      2 * ((G.degree x : ℝ) ^ 2 + (Gᶜ.degree x : ℝ) ^ 2) := by
    rw [hp x]
    nlinarith [sq_nonneg ((G.degree x : ℝ) - Gᶜ.degree x)]
  have hs := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => hv x)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_add_distrib] at hs
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [homDensity, Fintype.card_fin, path_count, Nat.cast_sum, Nat.cast_pow, ← add_div]
  field_simp
  nlinarith only [hs]

/-- On a loopless host of order `N > 0`, the diagonal correction to the graphon
identity for triangle density is exactly `1 / (2 * N ^ 2)`. -/
theorem goodman_density {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    let N : ℝ := Fintype.card V
    homDensity K3 G + homDensity K3 Gᶜ =
      (3 * (homDensity P2 G + homDensity P2 Gᶜ) - 1) / 2 + 1 / (2 * N ^ 2) := by
  dsimp only
  simp only [homDensity, Fintype.card_fin]
  have h : 2 * ((homCount K3 G : ℝ) + homCount K3 Gᶜ) + (Fintype.card V : ℝ) ^ 3 =
      3 * ((homCount P2 G : ℝ) + homCount P2 Gᶜ) + Fintype.card V := by
    exact_mod_cast goodman_counts G
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith only [h]

end TreeApicesCommonality
