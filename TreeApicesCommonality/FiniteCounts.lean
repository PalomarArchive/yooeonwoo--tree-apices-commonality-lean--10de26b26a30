module

public import TreeApicesCommonality.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

@[expose] public section

/-!
# Uniform control of non-injective maps

The loss in one colour is at most the difference between the total numbers of
maps and injections. This bound is independent of the host colouring.
-/

namespace TreeApicesCommonality

open Filter
open scoped Topology

/-- Discarding non-injective homomorphisms costs at most the number of all non-injective maps. -/
theorem homCount_le_injHomCount_add {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) :
    homCount H G ≤ injHomCount H G +
      (Fintype.card V ^ Fintype.card U - (Fintype.card V).descFactorial (Fintype.card U)) := by
  classical
  let P (f : U → V) := ∀ u v, H.Adj u v → G.Adj (f u) (f v)
  let split : {f : U → V // P f} → {f : U ↪ V // P f} ⊕ {f : U → V // ¬ f.Injective} :=
    fun f => if h : f.val.Injective then Sum.inl ⟨⟨f.val, h⟩, f.property⟩
      else Sum.inr ⟨f.val, h⟩
  have hs : split.Injective := by
    intro f g h
    apply Subtype.ext
    let forget : {f : U ↪ V // P f} ⊕ {f : U → V // ¬ f.Injective} → (U → V) :=
      Sum.elim (fun e => e.val) Subtype.val
    have left_inv (z : {f : U → V // P f}) : forget (split z) = z.val := by
      unfold split
      split <;> rfl
    simpa only [left_inv] using congrArg forget h
  have h := Fintype.card_le_of_injective split hs
  have hi : Fintype.card {f : U → V // f.Injective} = Fintype.card (U ↪ V) :=
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding U V)
  simpa only [homCount, injHomCount, P, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_subtype_compl, hi, Fintype.card_fun, Fintype.card_embedding_eq] using h

/-- A uniform asymptotic lower bound for two-colour homomorphism density also bounds
the density of labelled copies. -/
theorem common_of_homDensity {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj]
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ G : SimpleGraph (Fin N),
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) - δ ≤ homDensity H G + homDensity H Gᶜ) :
    IsCommon H := by
  classical
  let v := Fintype.card U
  have hnonzero : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ v ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun N hN => by positivity⟩
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp (isEquivalent_descFactorial v)
  intro ε hε
  have he := lt_mem_nhds (show 1 - ε / 4 < (1 : ℝ) by linarith)
  have hratio := ht.eventually he
  apply eventually_atTop.mp
  filter_upwards [h (ε / 2) (by positivity), hratio, eventually_ge_atTop 1] with N hhom hrat hN
  intro G
  have hp : 0 < (N : ℝ) ^ v := by positivity
  have hnat := Nat.descFactorial_le_pow N v
  have loss (J : SimpleGraph (Fin N)) : homDensity H J ≤
      (injHomCount H J : ℝ) / (N : ℝ)^v + (1 - (N.descFactorial v : ℝ) / (N : ℝ)^v) := by
    have hj := homCount_le_injHomCount_add H J
    rw [Fintype.card_fin] at hj
    change homCount H J ≤ injHomCount H J + (N ^ v - N.descFactorial v) at hj
    have hj' : (homCount H J : ℝ) ≤ (injHomCount H J : ℝ) +
        ((N : ℝ) ^ v - (N.descFactorial v : ℝ)) := by
      have hjR : (homCount H J : ℝ) ≤ (injHomCount H J : ℝ) +
          ((N ^ v - N.descFactorial v : ℕ) : ℝ) := by exact_mod_cast hj
      simpa [Nat.cast_sub hnat] using hjR
    simp only [homDensity, Fintype.card_fin]
    change (homCount H J : ℝ) / (N : ℝ)^v ≤ _
    rw [← div_self hp.ne', ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right hj' hp.le
  change 1 - ε / 4 < (N.descFactorial v : ℝ) / (N : ℝ)^v at hrat
  simp only [monoCopyCount, Nat.cast_add, add_div]
  linarith [loss G, loss Gᶜ, hhom G]

end TreeApicesCommonality
