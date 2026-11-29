module

public import TreeApicesCommonality.TriangleLaw
import Mathlib.Tactic

@[expose] public section

/-!
# One-colour entropy inequality

The shared anchor is the tuple of apex images. The vertex and edge marginals
guarantee adjacency on the full apex extension. The signs of the forest
coefficients then allow the path and edge entropy bounds to be substituted.
-/

namespace TreeApicesCommonality

open Finset
open scoped Classical

private theorem hom_pos_iff {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) :
    0 < homCount H G ↔ ∃ f : U → V, ∀ u v, H.Adj u v → G.Adj (f u) (f v) := by
  classical
  simp only [homCount, Nat.card_eq_fintype_card, Fintype.card_pos_iff, nonempty_subtype]

private theorem density_pos {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (H : SimpleGraph U) (G : SimpleGraph V) (h : 0 < homCount H G) : 0 < homDensity H G := by
  unfold homDensity
  positivity

private theorem log_density {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (H : SimpleGraph U) (G : SimpleGraph V) (h : 0 < homCount H G) :
    Real.log (homDensity H G) = Real.log (homCount H G) - Fintype.card U * Real.log (Fintype.card V) := by
  rw [homDensity, Real.log_div (by positivity) (by positivity), Real.log_pow]

/-- Finite-graph form of Chen's one-colour inequality. -/
theorem one_colour_proved {U V : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hq : 1 ≤ Fintype.card F.ConnectedComponent)
    (hn : 2 * Fintype.card F.ConnectedComponent ≤ Fintype.card U)
    (k : ℕ) (hk : 1 ≤ k) [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    let n := Fintype.card U
    let q := Fintype.card F.ConnectedComponent
    let a := k * (n - q)
    let b := (k - 1) * (n - 2 * q)
    let c := (n - 2 * q) + q * (k - 1)
    homDensity (apexGraph F k) G * (homDensity P2 G) ^ b * (homDensity K2 G) ^ c ≥
      (homDensity K3 G) ^ a := by
  classical
  dsimp only
  let n := Fintype.card U
  let q := Fintype.card F.ConnectedComponent
  let H := apexGraph F k
  change 1 ≤ q at hq
  change 2 * q ≤ n at hn
  have hnq : q ≤ n := by omega
  by_cases ht : homCount K3 G = 0
  · have ha : k * (n - q) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hz : homDensity K3 G = 0 := by simp [homDensity, ht]
    change _ ≥ (homDensity K3 G) ^ (k * (n - q))
    rw [hz, zero_pow ha]
    unfold homDensity
    positivity
  have ht' : 0 < homCount K3 G := Nat.pos_of_ne_zero ht
  obtain ⟨f,hf⟩ := (hom_pos_iff _ _).mp ht'
  have hadj := ((hom_K3_iff G f).mp hf).1
  have he : 0 < homCount K2 G := (hom_pos_iff _ _).mpr ⟨![f 0,f 1], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hadj | exact hadj.symm | exact False.elim (hij.ne rfl)⟩
  have hp : 0 < homCount P2 G := (hom_pos_iff _ _).mpr
    ⟨![f 0,f 1,f 0], (hom_P2_iff _ _).mpr ⟨hadj,hadj.symm⟩⟩
  obtain ⟨j,E,X,hs,hedge,hstar,hbook,hvertex,hE,hX⟩ := book_witness G k ht'
  obtain ⟨r,hrv,hre,hent⟩ := forest_law F hF j hs
  let enc (z : (Fin k → V) × (U → V)) : U ⊕ Fin k → V := Sum.elim z.2 z.1
  have hi : enc.Injective := by
    intro z w heq
    exact Prod.ext (funext fun i => congrFun heq (.inr i)) (funext fun u => congrFun heq (.inl u))
  have valid (z) (hz : 0 < r.mass z) : ∀ u v, H.Adj u v → G.Adj (enc z u) (enc z v) := by
    rintro (u | i) (v | l) h
    · exact hedge _ (hre u v h ▸ r.map_pos (sampleEdge u v) hz.ne')
    · exact hstar _ (hrv u ▸ r.map_pos (sampleVertex u) hz.ne') l
    · exact (hstar _ (hrv v ▸ r.map_pos (sampleVertex v) hz.ne') i).symm
    · exact False.elim h
  have hr := r.ent_le_log_hom H G enc hi valid
  have hH : 0 < homCount H G := by
    have hsup : ∃ z, 0 < r.mass z := by
      by_contra! hz
      have hz' (z) := le_antisymm (hz z) (r.nonneg z)
      have ht := r.total
      simp [hz'] at ht
    obtain ⟨z,hz⟩ := hsup
    exact (hom_pos_iff _ _).mpr ⟨enc z,valid z hz⟩
  have hA := (j.map (fun z => z.1.1)).ent_le_log_card univ (fun _ _ => mem_univ _)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hA
  change r.ent = ((n : ℝ) - q) * j.ent - (n - 2 * (q : ℝ)) * (j.map Prod.fst).ent -
    (q - 1 : ℝ) * (j.map (fun z => z.1.1)).ent at hent
  have hnr : 0 ≤ (n : ℝ) - 2 * q := sub_nonneg.mpr (by exact_mod_cast hn)
  have hqr : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
  have hkr : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hc : 0 ≤ ((n : ℝ) - 2 * q) + q * (k - 1 : ℝ) := by positivity
  have hb : 0 ≤ ((k : ℝ) - 1) * (n - 2 * (q : ℝ)) := mul_nonneg hkr hnr
  have h₁ := mul_le_mul_of_nonneg_left hvertex hnr
  have h₂ := mul_le_mul_of_nonneg_left hA hqr
  have h₃ := mul_le_mul_of_nonneg_left hE hc
  have h₄ := mul_le_mul_of_nonneg_left hX hb
  rw [hent, hbook] at hr
  let a := k * (n - q)
  let b := (k - 1) * (n - 2 * q)
  let c := n - 2 * q + q * (k - 1)
  change (homDensity K3 G)^a ≤ homDensity H G * (homDensity P2 G)^b * (homDensity K2 G)^c
  have p₁ := density_pos H G hH
  have p₂ := density_pos K2 G he
  have p₃ := density_pos K3 G ht'
  have p₄ := density_pos P2 G hp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,log_density _ _ ht', log_density _ _ hH,log_density _ _ hp,log_density _ _ he,
    Fintype.card_fin, H, Fintype.card_sum, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, a,b,c,
    Nat.cast_sub hn, Nat.cast_sub hk, Nat.cast_sub hnq, Nat.cast_one]
  change _ ≤ Real.log (homCount H G) - ((n : ℝ) + k) * Real.log (Fintype.card V) + _ + _
  nlinarith only [hr,h₁,h₂,h₃,h₄]

end TreeApicesCommonality
