module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

/-!
# Finite distributions and entropy

All distributions are finite sums of nonnegative real weights. Logarithms are
natural logarithms, so exponentiation converts an entropy bound to a count.
-/

namespace TreeApicesCommonality

open Finset
open scoped Classical

/-- A probability mass function on a finite type. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Expectation of a finite random variable. -/
noncomputable def avg (p : Law A) (h : A → ℝ) : ℝ := ∑ a, p.mass a * h a

theorem avg_congr (p : Law A) {f g : A → ℝ} (h : ∀ a, p.mass a ≠ 0 → f a = g a) :
    p.avg f = p.avg g := by
  unfold avg
  apply sum_congr rfl
  intro a _
  by_cases ha : p.mass a = 0 <;> simp [ha, h]

theorem avg_add (p : Law A) (f g : A → ℝ) :
    p.avg (fun a => f a + g a) = p.avg f + p.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (p : Law A) (f g : A → ℝ) :
    p.avg (fun a => f a - g a) = p.avg f - p.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_const (p : Law A) (c : ℝ) : p.avg (fun _ => c) = c := by
  simp [avg, ← sum_mul, p.total]

private theorem sum_fibers (f : A → B) (w : A → ℝ) (h : B → ℝ) :
    (∑ b, (∑ a, if f a = b then w a else 0) * h b) = ∑ a, w a * h (f a) := by
  classical
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul]

/-- Image distribution of a finite random variable. -/
noncomputable def map (p : Law A) (f : A → B) : Law B where
  mass b := ∑ a, if f a = b then p.mass a else 0
  nonneg b := sum_nonneg fun a _ => by split_ifs <;> positivity [p.nonneg a]
  total := by simpa using (sum_fibers f p.mass (fun _ => 1)).trans (by simpa using p.total)

theorem avg_map (p : Law A) (f : A → B) (h : B → ℝ) :
    (p.map f).avg h = p.avg (fun a => h (f a)) := sum_fibers f p.mass h

theorem mass_le_map (p : Law A) (f : A → B) (a : A) : p.mass a ≤ (p.map f).mass (f a) := by
  classical
  calc
    p.mass a = (if f a = f a then p.mass a else 0) := by simp
    _ ≤ _ := single_le_sum (f := fun x => if f x = f a then p.mass x else 0)
      (fun x _ => by split_ifs <;> positivity [p.nonneg x]) (mem_univ a)

theorem map_pos (p : Law A) (f : A → B) {a : A} (ha : p.mass a ≠ 0) :
    0 < (p.map f).mass (f a) := (lt_of_le_of_ne (p.nonneg a) (Ne.symm ha)).trans_le (p.mass_le_map f a)

@[ext] theorem ext_mass {p q : Law A} (h : ∀ a, p.mass a = q.mass a) : p = q := by
  cases p; cases q; congr; funext a; exact h a

private theorem avg_delta (p : Law A) (a : A) :
    p.avg (fun x => if x = a then 1 else 0) = p.mass a := by
  classical
  simp [avg, mul_ite]

theorem ext_avg {p q : Law A} (h : ∀ f, p.avg f = q.avg f) : p = q :=
  ext_mass fun a => by simpa only [avg_delta] using h (fun x => if x = a then 1 else 0)

@[simp] theorem map_map (p : Law A) (f : A → B) (g : B → C) :
    (p.map f).map g = p.map (fun a => g (f a)) :=
  ext_avg fun h => by simp only [avg_map]

@[simp] theorem map_id (p : Law A) : p.map (fun a => a) = p := ext_avg fun _ => by rw [avg_map]

theorem map_congr (p : Law A) {f g : A → B} (h : ∀ a, p.mass a ≠ 0 → f a = g a) :
    p.map f = p.map g := ext_avg fun _ => by
  rw [avg_map, avg_map]
  exact p.avg_congr fun a ha => by rw [h a ha]

theorem map_mass_pos_iff (p : Law A) (f : A → B) (b : B) :
    0 < (p.map f).mass b ↔ ∃ a, f a = b ∧ 0 < p.mass a := by
  classical
  constructor
  · contrapose!
    intro h
    change ∑ a, (if f a = b then p.mass a else 0) ≤ 0
    apply sum_nonpos
    intro a _
    split_ifs with he
    · exact h a he
    · rfl
  · rintro ⟨a, rfl, ha⟩
    exact p.map_pos f ha.ne'

theorem map_inj_mass (p : Law A) (f : A → B) (hf : Function.Injective f) (a : A) :
    (p.map f).mass (f a) = p.mass a := by
  classical
  simp [map, hf.eq_iff]

/-- Shannon entropy in natural logarithm units. -/
noncomputable def ent (p : Law A) : ℝ := -p.avg (fun a => Real.log (p.mass a))

theorem ent_map_injective (p : Law A) (f : A → B) (hf : Function.Injective f) :
    (p.map f).ent = p.ent := by simp [ent, avg_map, map_inj_mass p f hf]

theorem avg_sum {I : Type*} [Fintype I] (p : Law A) (h : I → A → ℝ) :
    p.avg (fun a => ∑ i, h i a) = ∑ i, p.avg (h i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

/-- Gibbs' inequality, with a reference mass whose total is at most one. -/
theorem gibbs (p : Law A) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a ≤ 1)
    (hp : ∀ a, p.mass a ≠ 0 → 0 < w a) : p.ent ≤ -p.avg (fun a => Real.log (w a)) := by
  have hi (a : A) : p.mass a * (Real.log (w a) - Real.log (p.mass a)) ≤ w a - p.mass a := by
    by_cases hz : p.mass a = 0
    · simpa [hz] using hw a
    have hpos : 0 < p.mass a := lt_of_le_of_ne (p.nonneg a) (Ne.symm hz)
    have ht := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hp a hz) hpos)) hpos.le
    rw [Real.log_div (hp a hz).ne' hz] at ht
    simp only [mul_sub, mul_one] at ht ⊢
    rw [show p.mass a * (w a / p.mass a) = w a by field_simp] at ht
    exact ht
  have H := sum_le_sum (s := (univ : Finset A)) (fun a _ => hi a)
  simp only [mul_sub, sum_sub_distrib, p.total] at H
  unfold ent avg
  linarith

/-- An entropy bound by the logarithm of the size of a finite support. -/
theorem ent_le_log_card (p : Law A) (S : Finset A) (hs : ∀ a, p.mass a ≠ 0 → a ∈ S) :
    p.ent ≤ Real.log S.card := by
  classical
  have hn : S.Nonempty := by
    by_contra! h
    have hall (a : A) : p.mass a = 0 := by by_contra he; simpa [h] using hs a he
    have := p.total
    simp [hall] at this
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  let w (a : A) : ℝ := if a ∈ S then (S.card : ℝ)⁻¹ else 0
  have hh := p.gibbs w (fun a => by dsimp [w]; positivity) (by
    simp [w, sum_ite_mem, hpos.ne']) (fun a ha => by simp [w, hs a ha, hpos])
  have hv : p.avg (fun a => Real.log (w a)) = p.avg (fun _ => -Real.log S.card) :=
    p.avg_congr fun a ha => by simp [w, hs a ha]
  simpa [hv, avg_const] using hh

/-- A uniform law on a finite nonempty set. -/
noncomputable def uniform (S : Finset A) (hs : S.Nonempty) : Law A where
  mass a := if a ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg a := by split_ifs <;> positivity
  total := by
    have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    simp [sum_ite_mem, h]

theorem ent_uniform (S : Finset A) (hs : S.Nonempty) : (uniform S hs).ent = Real.log S.card := by
  unfold ent
  rw [show (uniform S hs).avg (fun a => Real.log ((uniform S hs).mass a)) =
      (uniform S hs).avg (fun _ => - Real.log S.card) from (uniform S hs).avg_congr (by
        intro a ha
        by_cases h : a ∈ S <;> simp_all [uniform])]
  simp [avg_const]

end Law
end TreeApicesCommonality
