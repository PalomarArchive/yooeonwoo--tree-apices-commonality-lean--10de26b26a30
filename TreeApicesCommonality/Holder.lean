module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

/-!
# Two-row Hölder inequality

Normalize each column to sum to one and apply the arithmetic–geometric mean
inequality separately to the two rows. Repeating a column implements integral weights.
-/

namespace TreeApicesCommonality
open Finset

private theorem holder_rows {I : Type*} [Fintype I] [Nonempty I] (u v : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : x ^ Fintype.card I ≤ ∏ i, u i) (h₁ : y ^ Fintype.card I ≤ ∏ i, v i) :
    (x+y) ^ Fintype.card I ≤ ∏ i, (u i + v i) := by
  classical
  let m := Fintype.card I
  have hm : m ≠ 0 := Fintype.card_ne_zero
  have mpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  by_cases hs : ∀ i, 0 < u i + v i
  · let c (i : I) := u i + v i
    let g := (∏ i, c i) ^ (m⁻¹ : ℝ)
    have hp : 0 < ∏ i, c i := prod_pos fun i _ => hs i
    have hg : 0 < g := Real.rpow_pos_of_pos hp _
    have hgpow : g^m = ∏ i, c i := Real.rpow_inv_natCast_pow hp.le hm
    have bound (z : ℝ) (f : I → ℝ) (hz : 0 ≤ z) (hf : ∀ i, 0 ≤ f i)
        (hb : z^m ≤ ∏ i, f i) : z / g ≤ (∑ i, f i / c i) / m := by
      have hh : (z/g)^m ≤ ∏ i, (f i / c i) := by
        rw [div_pow, hgpow, prod_div_distrib]
        exact div_le_div_of_nonneg_right hb hp.le
      have ha := Real.geom_mean_le_arith_mean (univ : Finset I) (fun _ => (1 : ℝ))
        (fun i => f i / c i) (by simp) (by simpa [m] using mpos)
        (fun i _ => div_nonneg (hf i) (hs i).le)
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Real.rpow_one, one_mul] at ha
      have hroot := Real.rpow_le_rpow (pow_nonneg (div_nonneg hz hg.le) m) hh
        (inv_nonneg.mpr mpos.le)
      rw [Real.pow_rpow_inv_natCast (div_nonneg hz hg.le) hm] at hroot
      exact hroot.trans ha
    have hsum : (∑ i, u i / c i) + (∑ i, v i / c i) = m := by
      rw [← sum_add_distrib]
      simpa only [← add_div, div_self (hs _).ne', sum_const, card_univ, nsmul_eq_mul, mul_one] using
        (show (∑ i, (u i + v i) / c i) = (m : ℝ) by simp [c, (hs _).ne', m])
    have hh := add_le_add (bound x u hx hu h₀) (bound y v hy hv h₁)
    rw [← add_div, ← add_div, hsum, div_self mpos.ne', div_le_iff₀ hg, one_mul] at hh
    exact (pow_le_pow_left₀ (add_nonneg hx hy) hh m).trans_eq hgpow
  · push Not at hs
    obtain ⟨i,hi⟩ := hs
    have ui : u i = 0 := by linarith [hu i,hv i]
    have vi : v i = 0 := by linarith [hu i,hv i]
    rw [prod_eq_zero (mem_univ i) ui] at h₀
    rw [prod_eq_zero (mem_univ i) vi] at h₁
    have xz : x = 0 := by by_contra h; exact (not_lt_of_ge h₀) (pow_pos (lt_of_le_of_ne hx (Ne.symm h)) _)
    have yz : y = 0 := by by_contra h; exact (not_lt_of_ge h₁) (pow_pos (lt_of_le_of_ne hy (Ne.symm h)) _)
    rw [xz,yz,zero_add,zero_pow hm]
    exact prod_nonneg fun i _ => add_nonneg (hu i) (hv i)

/-- A one-colour product bound in each row gives a two-colour product bound.
The `d` constant columns account for the number of extra forest components. -/
theorem holder_colours (b c d : ℕ) {t₀ t₁ x₀ x₁ p₀ p₁ e₀ e₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (h₀ : t₀ ^ (1 + b + c + d) ≤ x₀ * p₀ ^ b * e₀ ^ c)
    (h₁ : t₁ ^ (1 + b + c + d) ≤ x₁ * p₁ ^ b * e₁ ^ c) :
    (t₀+t₁) ^ (1+b+c+d) ≤ (x₀+x₁) * (p₀+p₁)^b * (e₀+e₁)^c * 2^d := by
  let I := ((Unit ⊕ Fin b) ⊕ Fin c) ⊕ Fin d
  let row (x p e : ℝ) : I → ℝ := Sum.elim (Sum.elim (Sum.elim (fun _ => x) (fun _ => p))
    (fun _ => e)) (fun _ => 1)
  have hpos (x p e : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (he : 0 ≤ e) (i : I) :
      0 ≤ row x p e i := by rcases i with (((u|l)|l)|l) <;> simp [row, *]
  have cardI : Fintype.card I = 1+b+c+d := by simp [I]
  have prod_row (x p e : ℝ) : ∏ i, row x p e i = x * p^b * e^c := by
    simp [I,row,Fintype.prod_sum_type]
  have hh := holder_rows (row x₀ p₀ e₀) (row x₁ p₁ e₁)
    (hpos _ _ _ hx₀ hp₀ he₀) (hpos _ _ _ hx₁ hp₁ he₁) ht₀ ht₁
    (by rwa [cardI,prod_row]) (by rwa [cardI,prod_row])
  simpa [I,row,Fintype.prod_sum_type,show (1:ℝ)+1=2 by norm_num] using hh

end TreeApicesCommonality
