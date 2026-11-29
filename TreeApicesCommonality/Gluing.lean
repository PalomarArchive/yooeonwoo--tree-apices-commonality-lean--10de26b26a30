module

public import TreeApicesCommonality.Entropy
import Mathlib.Tactic

@[expose] public section

/-!
# Gluing finite distributions

Given two laws with a shared marginal, sample from one and append the missing
coordinate using the other's conditional law. This gives the greatest joint
entropy among all extensions with those marginals.
-/

namespace TreeApicesCommonality.Law

open Finset
open scoped Classical

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem mass_fst (j : Law (B × C)) (b : B) : (j.map Prod.fst).mass b = ∑ c, j.mass (b,c) := by
  classical
  simp only [map, Fintype.sum_prod_type]
  rw [sum_comm]
  simp

/-- The row of conditional weights, zero on conditioning events of mass zero. -/
noncomputable def row (j : Law (B × C)) (b : B) (c : C) : ℝ :=
  j.mass (b,c) / (j.map Prod.fst).mass b

theorem row_nonneg (j : Law (B × C)) (b : B) (c : C) : 0 ≤ j.row b c :=
  div_nonneg (j.nonneg _) ((j.map Prod.fst).nonneg _)

theorem row_total (j : Law (B × C)) (b : B) (h : (j.map Prod.fst).mass b ≠ 0) :
    ∑ c, j.row b c = 1 := by simp only [row, ← sum_div, ← mass_fst, div_self h]

theorem marginal_mul_row (j : Law (B × C)) (b : B) (c : C) :
    (j.map Prod.fst).mass b * j.row b c = j.mass (b,c) := by
  by_cases h : (j.map Prod.fst).mass b = 0
  · have hle := j.mass_le_map Prod.fst (b,c)
    simp only at hle
    rw [h] at hle
    simp [h, le_antisymm hle (j.nonneg _)]
  · unfold row
    field_simp

/-- Append a new coordinate with the prescribed conditional distribution. -/
noncomputable def glue (p : Law A) (f : A → B) (j : Law (B × C))
    (hm : p.map f = j.map Prod.fst) : Law (A × C) where
  mass x := p.mass x.1 * j.row (f x.1) x.2
  nonneg x := mul_nonneg (p.nonneg _) (j.row_nonneg _ _)
  total := by
    rw [Fintype.sum_prod_type, ← p.total]
    apply sum_congr rfl
    intro a _
    dsimp only
    by_cases ha : p.mass a = 0
    · simp [ha]
    · rw [← mul_sum, j.row_total _ (hm ▸ (p.map_pos f ha).ne'), mul_one]

theorem glue_fst (p : Law A) (f : A → B) (j : Law (B × C)) (hm : p.map f = j.map Prod.fst) :
    (glue p f j hm).map Prod.fst = p := by
  apply ext_mass
  intro a
  rw [mass_fst]
  simp only [glue, ← mul_sum]
  by_cases ha : p.mass a = 0
  · simp [ha]
  · rw [j.row_total _ (hm ▸ (p.map_pos f ha).ne'), mul_one]

theorem glue_pair (p : Law A) (f : A → B) (j : Law (B × C)) (hm : p.map f = j.map Prod.fst) :
    (glue p f j hm).map (fun z => (f z.1,z.2)) = j := by
  apply ext_avg
  intro h
  rw [avg_map]
  change (∑ t : A × C, (p.mass t.1 * j.row (f t.1) t.2) * h (f t.1,t.2)) = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  change p.avg (fun a => ∑ c, j.row (f a) c * h (f a,c)) = _
  rw [← p.avg_map f (fun b => ∑ c, j.row b c * h (b,c)), hm]
  simp only [avg, Fintype.sum_prod_type, mul_sum, ← mul_assoc, marginal_mul_row]

private theorem cross_glue (r : Law (A × C)) (f : A → B) (p : Law A) (j : Law (B × C))
    (hp : r.map Prod.fst = p) (hj : r.map (fun t => (f t.1,t.2)) = j)
    (hm : p.map f = j.map Prod.fst) :
    -r.avg (fun t => Real.log ((glue p f j hm).mass t)) =
      p.ent + j.ent - (p.map f).ent := by
  have h := r.avg_congr (f := fun t => Real.log ((glue p f j hm).mass t))
    (g := fun t => Real.log (p.mass t.1) + Real.log (j.mass (f t.1,t.2)) -
      Real.log ((p.map f).mass (f t.1))) (by
      intro t ht
      have h₁ := r.map_pos Prod.fst ht
      have h₂ := r.map_pos (fun t : A × C => (f t.1,t.2)) ht
      rw [hp] at h₁
      rw [hj] at h₂
      have h₃ := p.map_pos f h₁.ne'
      simp only [glue, row, ← hm, Real.log_mul h₁.ne' (div_ne_zero h₂.ne' h₃.ne'),
        Real.log_div h₂.ne' h₃.ne']
      ring)
  rw [h, avg_sub, avg_add]
  rw [← r.avg_map Prod.fst (fun a => Real.log (p.mass a)), hp,
    ← r.avg_map (fun t => (f t.1,t.2)) (fun bc => Real.log (j.mass bc)), hj]
  have h₃ := r.avg_map Prod.fst (fun a => Real.log ((p.map f).mass (f a)))
  rw [hp, ← p.avg_map f (fun b => Real.log ((p.map f).mass b))] at h₃
  rw [← h₃]
  unfold ent
  ring

/-- The entropy identity for the conditionally independent extension. -/
theorem ent_glue (p : Law A) (f : A → B) (j : Law (B × C)) (hm : p.map f = j.map Prod.fst) :
    (glue p f j hm).ent = p.ent + j.ent - (p.map f).ent :=
  cross_glue _ f p j (glue_fst ..) (glue_pair ..) hm

/-- Deconditioning inequality for any extension that agrees on both marginals. -/
theorem ent_le_glue (r : Law (A × C)) (f : A → B) :
    r.ent ≤ (r.map Prod.fst).ent + (r.map (fun t => (f t.1,t.2))).ent -
      (r.map (fun t => f t.1)).ent := by
  let p := r.map Prod.fst
  let j := r.map (fun t => (f t.1,t.2))
  have hm : p.map f = j.map Prod.fst := by simp [p,j]
  let g := glue p f j hm
  have hh := r.gibbs g.mass g.nonneg g.total.le (fun t ht => by
    have h₁ := r.map_pos Prod.fst ht
    have h₂ := r.map_pos (fun t => (f t.1,t.2)) ht
    have h₃ := p.map_pos f h₁.ne'
    rw [hm] at h₃
    exact mul_pos h₁ (div_pos h₂ h₃))
  rw [cross_glue r f p j rfl rfl hm] at hh
  simpa [p,j] using hh

end TreeApicesCommonality.Law
