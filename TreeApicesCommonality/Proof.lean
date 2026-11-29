module

public import TreeApicesCommonality.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

@[expose] public section

/-!
# Averaging over two-colourings

A mask assigns one bit to each unordered pair of host vertices. Bits on the diagonal
have no effect on the simple graph. An embedding prescribes exactly one bit per
source edge, so the fraction of masks making it red is exactly the inverse power of two.
-/

namespace TreeApicesCommonality

open Finset SimpleGraph
open scoped Classical

private abbrev Mask (N : ℕ) := Finset (Sym2 (Fin N))

private def red {N : ℕ} (S : Mask N) : SimpleGraph (Fin N) :=
  fromEdgeSet (S : Set (Sym2 (Fin N)))

private theorem red_compl {N : ℕ} (S : Mask N) : red Sᶜ = (red S)ᶜ := by
  ext x y
  simp only [red, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_compl, compl_adj]
  tauto

private theorem hits_iff {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] {N : ℕ} (f : U ↪ Fin N) (S : Mask N) :
    (∀ u v, H.Adj u v → (red S).Adj (f u) (f v)) ↔
      H.edgeFinset.map f.sym2Map ⊆ S := by
  constructor
  · intro h e he
    obtain ⟨d, hd, hde⟩ := Finset.mem_map.mp he
    rw [← hde]
    refine Sym2.inductionOn (f := fun z => z ∈ H.edgeFinset → f.sym2Map z ∈ S) d ?_ hd
    intro u v huv
    exact ((fromEdgeSet_adj _).mp (h u v (H.mem_edgeSet.mp (mem_edgeFinset.mp huv)))).1
  · intro h u v huv
    apply (fromEdgeSet_adj _).mpr
    exact ⟨h (Finset.mem_map.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, rfl⟩),
      f.injective.ne huv.ne⟩

private theorem red_copies {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] {N : ℕ} (S : Mask N) :
    injHomCount H (red S) =
      ∑ f : U ↪ Fin N, if H.edgeFinset.map f.sym2Map ⊆ S then 1 else 0 := by
  classical
  simp only [injHomCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_boole, Nat.cast_id]
  congr 1
  ext f
  simp [hits_iff]

private theorem mask_count {N : ℕ} (E : Mask N) :
    (∑ S : Mask N, if E ⊆ S then 1 else 0 : ℕ) * 2 ^ E.card =
      Fintype.card (Mask N) := by
  classical
  have heq : (univ.filter (fun S : Mask N => E ⊆ S)) = Icc E univ := by
    ext; simp
  rw [Finset.sum_boole, Nat.cast_id, heq, Finset.card_Icc_finset (subset_univ _),
    ← pow_add, Nat.sub_add_cancel (card_le_card (subset_univ E))]
  simp [Mask]

private theorem total_red {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (N : ℕ) :
    (∑ S : Mask N, injHomCount H (red S)) * 2 ^ H.edgeFinset.card =
      Fintype.card (Mask N) * Fintype.card (U ↪ Fin N) := by
  classical
  simp_rw [red_copies]
  rw [Finset.sum_comm, Finset.sum_mul]
  calc
    _ = ∑ _f : U ↪ Fin N, Fintype.card (Mask N) := by
      apply Finset.sum_congr rfl
      intro f _
      simpa using mask_count (H.edgeFinset.map f.sym2Map)
    _ = _ := by simp [mul_comm]

private theorem total_mono {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (N : ℕ) :
    (∑ S : Mask N, monoCopyCount H (red S)) * 2 ^ H.edgeFinset.card =
      Fintype.card (Mask N) * (2 * Fintype.card (U ↪ Fin N)) := by
  classical
  let e : Mask N ≃ Mask N := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have hs := e.sum_comp (fun S => injHomCount H (red S))
  change (∑ S : Mask N, injHomCount H (red Sᶜ)) = _ at hs
  simp only [monoCopyCount, ← red_compl, Finset.sum_add_distrib, hs, add_mul, total_red]
  ring

/-- Averaging over all masks yields a colouring meeting the random-colouring upper bound. -/
theorem multiplicity_upper_proved {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (N : ℕ) (hN : 1 ≤ N) :
    ∃ G : SimpleGraph (Fin N), (monoCopyCount H G : ℝ) / (N : ℝ) ^ Fintype.card U ≤
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) := by
  classical
  have hle : Fintype.card (U ↪ Fin N) ≤ N ^ Fintype.card U := by
    simpa using Fintype.card_le_of_injective (fun f : U ↪ Fin N => (f : U → Fin N))
      Function.Embedding.coe_injective
  have hav : ∑ S : Mask N, monoCopyCount H (red S) * 2 ^ H.edgeFinset.card ≤
      ∑ _S : Mask N, 2 * N ^ Fintype.card U := by
    rw [← Finset.sum_mul, total_mono]
    simpa using Nat.mul_le_mul_left (Fintype.card (Mask N)) (Nat.mul_le_mul_left 2 hle)
  obtain ⟨S, _, hS⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  refine ⟨red S, ?_⟩
  rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hS

end TreeApicesCommonality
