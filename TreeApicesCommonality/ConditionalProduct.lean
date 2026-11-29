module

public import TreeApicesCommonality.Gluing
import Mathlib.Tactic

@[expose] public section

/-!
# Conditionally independent families

A finite family of laws with a common first marginal can share that first
coordinate. The conditional product attains the entropy upper bound for
every coupling with the prescribed individual marginals.
-/

namespace TreeApicesCommonality.Law

open Finset
open scoped Classical

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

private theorem weighted_eval (w : ∀ i, X i → ℝ) (hw : ∀ i, ∑ x, w i x = 1)
    (i : I) (g : X i → ℝ) :
    (∑ x : ∀ i, X i, (∏ j, w j (x j)) * g (x i)) = ∑ z, w i z * g z := by
  classical
  let h := Function.update (fun j => fun _ : X j => (1 : ℝ)) i g
  have prod_h (x : ∀ j, X j) : ∏ j, h j (x j) = g (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro j _ hji; simp [h, Function.update_of_ne hji]
    · simp
  calc
    _ = ∑ x : ∀ i, X i, ∏ j, (w j (x j) * h j (x j)) := by simp only [prod_mul_distrib, prod_h]
    _ = ∏ j, ∑ z, w j z * h j z := (Fintype.prod_sum (fun (j : I) (z : X j) => w j z * h j z)).symm
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp [h]
      · intro j _ hji; simp [h, Function.update_of_ne hji, hw]
      · simp

variable (p : Law B) (j : ∀ i, Law (B × X i)) (hm : ∀ i, (j i).map Prod.fst = p)

/-- Product of the conditional rows of the prescribed laws. -/
noncomputable def family (hm : ∀ i, (j i).map Prod.fst = p) : Law (B × ((i : I) → X i)) where
  mass t := p.mass t.1 * ∏ i, (j i).row t.1 (t.2 i)
  nonneg t := mul_nonneg (p.nonneg _) (prod_nonneg fun i _ => (j i).row_nonneg _ _)
  total := by
    rw [Fintype.sum_prod_type, ← p.total]
    apply sum_congr rfl
    intro b _
    dsimp only
    rw [← mul_sum, ← Fintype.prod_sum (fun (i : I) (x : X i) => (j i).row b x)]
    by_cases hb : p.mass b = 0
    · simp [hb]
    · simp [(fun i => (j i).row_total b (by rwa [hm]))]

theorem family_fst : (family p j hm).map Prod.fst = p := by
  apply ext_mass
  intro b
  rw [mass_fst]
  change (∑ x : ∀ i, X i, p.mass b * ∏ i, (j i).row b (x i)) = _
  rw [← mul_sum, ← Fintype.prod_sum (fun (i : I) (x : X i) => (j i).row b x)]
  by_cases hb : p.mass b = 0
  · simp [hb]
  · simp [(fun i => (j i).row_total b (by rwa [hm]))]

theorem family_coord (i : I) :
    (family p j hm).map (fun t => (t.1,t.2 i)) = j i := by
  apply ext_avg
  intro h
  rw [avg_map]
  simp only [avg, family, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hb : p.mass b = 0
  · have hh (x : X i) : (j i).mass (b,x) = 0 := by
      rw [← marginal_mul_row, hm, hb, zero_mul]
    simp [hb, hh]
  · have hrow (l : I) := (j l).row_total b (by rwa [hm])
    rw [weighted_eval _ hrow i (fun z => h (b,z)), mul_sum]
    apply sum_congr rfl
    intro z _
    rw [← mul_assoc, ← hm i, marginal_mul_row]

private theorem family_cross (r : Law (B × ((i : I) → X i)))
    (hp : r.map Prod.fst = p) (hj : ∀ i : I, r.map (fun t => (t.1,t.2 i)) = j i) :
    - r.avg (fun t => Real.log ((family p j hm).mass t)) =
      p.ent + ∑ i, ((j i).ent - p.ent) := by
  have h := r.avg_congr (f := fun t => Real.log ((family p j hm).mass t))
    (g := fun t => Real.log (p.mass t.1) + ∑ i, (Real.log ((j i).mass (t.1,t.2 i)) -
      Real.log (p.mass t.1))) (by
      intro t ht
      have hpos : 0 < p.mass t.1 := hp ▸ r.map_pos Prod.fst ht
      have hi (i : I) : 0 < (j i).mass (t.1,t.2 i) :=
        hj i ▸ r.map_pos (fun t => (t.1,t.2 i)) ht
      have hrow (i : I) : (j i).row t.1 (t.2 i) ≠ 0 := by
        simp only [row, hm]
        exact div_ne_zero (hi i).ne' hpos.ne'
      change Real.log (p.mass t.1 * ∏ i, (j i).row t.1 (t.2 i)) = _
      rw [Real.log_mul hpos.ne' (prod_ne_zero_iff.mpr fun i _ => hrow i),
        Real.log_prod (fun i _ => hrow i)]
      congr 1
      apply sum_congr rfl
      intro i _
      simp only [row, hm, Real.log_div (hi i).ne' hpos.ne'])
  rw [h, avg_add, avg_sum]
  have h₁ : r.avg (fun t => Real.log (p.mass t.1)) = -p.ent := by
    rw [← r.avg_map Prod.fst (fun b => Real.log (p.mass b)), hp, ent, neg_neg]
  have h₂ (i : I) : r.avg (fun t => Real.log ((j i).mass (t.1,t.2 i))) = -(j i).ent := by
    rw [← r.avg_map (fun t => (t.1,t.2 i)) (fun z => Real.log ((j i).mass z)), hj, ent, neg_neg]
  simp only [avg_sub, h₁, h₂, neg_sub_neg, neg_add_rev, ← sum_neg_distrib, neg_sub, neg_neg]
  ring

/-- Total entropy of the conditionally independent collection. -/
theorem family_ent : (family p j hm).ent = p.ent + ∑ i, ((j i).ent - p.ent) :=
  family_cross p j hm _ (family_fst ..) (family_coord p j hm)

/-- Conditional subadditivity, allowing different coordinate spaces. -/
theorem ent_le_family (r : Law (B × ((i : I) → X i))) :
    r.ent ≤ (r.map Prod.fst).ent +
      ∑ i, ((r.map (fun t => (t.1,t.2 i))).ent - (r.map Prod.fst).ent) := by
  let p := r.map Prod.fst
  let j (i : I) := r.map (fun t => (t.1,t.2 i))
  have hm (i : I) : (j i).map Prod.fst = p := by simp [p,j]
  let g := family p j hm
  have hh := r.gibbs g.mass g.nonneg g.total.le (fun t ht => by
    have hp := r.map_pos Prod.fst ht
    apply mul_pos hp
    apply Finset.prod_pos
    intro i _
    have hj := r.map_pos (fun t => (t.1,t.2 i)) ht
    exact div_pos hj (hm i ▸ hp))
  rw [family_cross p j hm r rfl (fun _ => rfl)] at hh
  exact hh

end TreeApicesCommonality.Law
