module

public import TreeApicesCommonality.OneColour
public import TreeApicesCommonality.Holder
public import TreeApicesCommonality.FiniteCounts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# From one colour to Ramsey multiplicity

For a host of order `N ≥ 16`, Goodman's finite identity gives the quantitative
bound `m(K₃) ≥ (1 - 16/N) m(P₂)²`. The loss tends uniformly to zero, so the
finite Hölder bound yields the asymptotic version of Lemma 3.2.
-/

namespace TreeApicesCommonality

open Finset Filter
open scoped Classical Topology

private theorem density_nonneg {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) : 0 ≤ homDensity H G := by
  unfold homDensity; positivity

private theorem mono_le_one {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (H : SimpleGraph U) (G : SimpleGraph V) {x y : U} (hxy : H.Adj x y) :
    homDensity H G + homDensity H Gᶜ ≤ 1 := by
  classical
  let S (J : SimpleGraph V) := univ.filter fun f : U → V => ∀ u v, H.Adj u v → J.Adj (f u) (f v)
  have hs (J : SimpleGraph V) : (S J).card = homCount H J := by
    simp [S,homCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have memS (J : SimpleGraph V) (f : U → V) : f ∈ S J ↔ ∀ u v, H.Adj u v → J.Adj (f u) (f v) := by simp [S]
  have hd : Disjoint (S G) (S Gᶜ) := by
    rw [Finset.disjoint_left]
    intro f h h'
    exact (((memS Gᶜ f).mp h') x y hxy).2 (((memS G f).mp h) x y hxy)
  have hcard : (S G).card + (S Gᶜ).card ≤ Fintype.card V ^ Fintype.card U := by
    rw [← card_union_of_disjoint hd]
    simpa using card_le_univ (S G ∪ S Gᶜ)
  simp only [hs] at hcard
  rw [homDensity,homDensity,← add_div, div_le_one (by positivity)]
  exact_mod_cast hcard

private theorem triangle_lower {N : ℕ} (hN : 16 ≤ N) (G : SimpleGraph (Fin N)) :
    (1 - 16 / (N : ℝ)) * (homDensity P2 G + homDensity P2 Gᶜ)^2 ≤
      homDensity K3 G + homDensity K3 Gᶜ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let s := homDensity P2 G + homDensity P2 Gᶜ
  have hs : (1 - 1 / (N : ℝ))^2 / 2 ≤ s := by simpa [s] using goodman_path_lower G
  have hs₁ : s ≤ 1 := mono_le_one P2 G (show P2.Adj 0 1 from Or.inl rfl)
  have ht := goodman_density G
  simp only [Fintype.card_fin] at ht
  let d := 1 / (N : ℝ)
  have hp : 0 < (N : ℝ) := by positivity
  have hsmall : d ≤ 1/16 := by dsimp [d]; rw [div_le_div_iff₀ hp (by norm_num)]; simpa using (show (16 : ℝ) ≤ N by exact_mod_cast hN)
  have hdn : 0 ≤ d := by dsimp [d]; positivity
  change (1-d)^2 / 2 ≤ s at hs
  have hsl : 1/2-d ≤ s := by nlinarith only [hs, sq_nonneg d]
  have hsl' : 1/4 ≤ s := by linarith
  have hprod := mul_nonneg (show 0 ≤ s-(1/2-d) by linarith) (sub_nonneg.mpr hs₁)
  have hsq : 1/16 ≤ s^2 := by nlinarith only [hsl', sq_nonneg (s-1/4)]
  have hc : 0 ≤ 1 / (2 * (N : ℝ)^2) := by positivity
  change _ = (3*s-1)/2 + _ at ht
  rw [ht]
  change (1 - 16 / (N : ℝ))*s^2 ≤ _
  rw [show (16 : ℝ)/N = 16*d by dsimp [d]; ring]
  nlinarith only [hprod, mul_nonneg hdn (show 0 ≤ s by linarith),
    mul_nonneg hdn (sub_nonneg.mpr hsq), hc]

private theorem coeff_cancel (q : ℕ) (hq : 1 ≤ q) :
    (2 : ℝ)^(1-(q : ℤ)) * 2^(q-1) = 1 := by
  rw [← zpow_natCast (2 : ℝ) (q-1), ← zpow_add₀ (by norm_num), Nat.cast_sub hq]
  simp

/-- Uniform finite asymptotic form of the two-colour forest inequality. -/
theorem two_colour_proved {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hq : 1 ≤ Fintype.card F.ConnectedComponent)
    (hn : 2 * Fintype.card F.ConnectedComponent ≤ Fintype.card U)
    (k : ℕ) (hk : 1 ≤ k) :
    let q := Fintype.card F.ConnectedComponent
    let H := apexGraph F k
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : SimpleGraph (Fin N),
      (2 : ℝ) ^ (1 - (q : ℤ)) *
        (homDensity P2 G + homDensity P2 Gᶜ) ^ (H.edgeFinset.card - q) - ε ≤
          homDensity H G + homDensity H Gᶜ := by
  classical
  dsimp only
  let n := Fintype.card U
  let q := Fintype.card F.ConnectedComponent
  let H := apexGraph F k
  let a := k*(n-q)
  let b := (k-1)*(n-2*q)
  let c := n-2*q+q*(k-1)
  let d := H.edgeFinset.card-q
  let C := (2 : ℝ)^(1-(q : ℤ))
  change 1 ≤ q at hq
  change 2*q ≤ n at hn
  have hnq : q ≤ n := by omega
  have euler : F.edgeFinset.card + q = n := forest_euler F hF
  have eap : H.edgeFinset.card = F.edgeFinset.card + n*k := apex_edges F k
  have hqedge : q ≤ H.edgeFinset.card := by omega
  have habc : a = 1+b+c+(q-1) := by
    dsimp [a,b,c]
    zify [Nat.cast_sub hnq, Nat.cast_sub hn, Nat.cast_sub hk, Nat.cast_sub hq]
    ring
  have hab : 2*a = d+b := by
    dsimp [a,b,d]
    zify [Nat.cast_sub hnq, Nat.cast_sub hn, Nat.cast_sub hk, Nat.cast_sub hqedge]
    have h₁ : (F.edgeFinset.card : ℤ) + q = n := by exact_mod_cast euler
    have h₂ : (H.edgeFinset.card : ℤ) = F.edgeFinset.card + (n : ℤ)*k := by exact_mod_cast eap
    linarith
  have hc : 0 < C := by dsimp [C]; positivity
  have hlim : Tendsto (fun N : ℕ => C * (1 - 16 / (N : ℝ))^a) atTop (𝓝 C) := by
    have hz : Tendsto (fun N : ℕ => 16 / (N : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_div_atTop_nhds_zero_nat (16 : ℝ)
    simpa using (tendsto_const_nhds (x := C)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow a)
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [hlim.eventually (lt_mem_nhds (show C-ε < C by linarith)), eventually_ge_atTop 16]
    with N hclose hN
  intro G
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let S := homDensity P2 G + homDensity P2 Gᶜ
  let X := homDensity H G + homDensity H Gᶜ
  let T := homDensity K3 G + homDensity K3 Gᶜ
  let E := homDensity K2 G + homDensity K2 Gᶜ
  let z := 1-16/(N : ℝ)
  have hn' : 0 < (N : ℝ) := by positivity
  have hz : 0 ≤ z := by dsimp [z]; rw [sub_nonneg, div_le_one hn']; exact_mod_cast hN
  have hz₁ : z ≤ 1 := by dsimp [z]; exact sub_le_self _ (by positivity)
  have hS : 0 ≤ S := add_nonneg (density_nonneg ..) (density_nonneg ..)
  have hS₁ : S ≤ 1 := mono_le_one P2 G (show P2.Adj 0 1 from Or.inl rfl)
  have hSpos : 0 < S := by
    have hl := goodman_path_lower G
    simp only [Fintype.card_fin] at hl
    apply lt_of_lt_of_le _ hl
    have hf : 1/(N : ℝ) < 1 := by rw [div_lt_one hn']; exact_mod_cast (show 1 < N by omega)
    positivity [sub_pos.mpr hf]
  have hE : 0 ≤ E := add_nonneg (density_nonneg ..) (density_nonneg ..)
  have hE₁ : E ≤ 1 := mono_le_one K2 G (show K2.Adj 0 1 by simp [K2])
  have hX : 0 ≤ X := add_nonneg (density_nonneg ..) (density_nonneg ..)
  have key (J : SimpleGraph (Fin N)) : (homDensity K3 J)^(1+b+c+(q-1)) ≤
      homDensity H J * (homDensity P2 J)^b * (homDensity K2 J)^c := by
    rw [← habc]
    exact one_colour_proved F hF hq hn k hk J
  have hh : T^a ≤ X*S^b*E^c*2^(q-1) := by
    rw [habc]
    exact holder_colours b c (q-1) (density_nonneg ..) (density_nonneg ..) (density_nonneg ..)
      (density_nonneg ..) (density_nonneg ..) (density_nonneg ..) (density_nonneg ..)
      (density_nonneg ..) (key G) (key Gᶜ)
  have htri : z*S^2 ≤ T := triangle_lower hN G
  have hpoly : z^a * S^d ≤ X * 2^(q-1) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hSpos b)).mp
    calc
      (z^a*S^d)*S^b = (z*S^2)^a := by rw [mul_pow, ← pow_mul, hab, pow_add]; ring
      _ ≤ T^a := pow_le_pow_left₀ (mul_nonneg hz (sq_nonneg _)) htri _
      _ ≤ X*S^b*E^c*2^(q-1) := hh
      _ ≤ X*S^b*1*2^(q-1) := by gcongr; exact pow_le_one₀ hE hE₁
      _ = _ := by ring
  have hv := mul_le_mul_of_nonneg_left hpoly hc.le
  have hcanc : C*2^(q-1) = 1 := coeff_cancel q hq
  have hgood : C*z^a*S^d ≤ X := by
    calc
      C*z^a*S^d = C*(z^a*S^d) := by ring
      _ ≤ C*(X*2^(q-1)) := hv
      _ = X*(C*2^(q-1)) := by ring
      _ = X := by rw [hcanc,mul_one]
  change C-ε < C*z^a at hclose
  change C*S^d-ε ≤ X
  have hm : 0 ≤ (C - C*z^a)*(1-S^d) :=
    mul_nonneg (by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (pow_le_one₀ hz hz₁ : z^a ≤ 1))])
      (sub_nonneg.mpr (pow_le_one₀ hS hS₁))
  nlinarith only [hm,hclose,hgood]

/-- The forest commonality conclusion in the finite, labelled-copy formulation. -/
theorem forest_common_proved {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hq : 1 ≤ Fintype.card F.ConnectedComponent)
    (hn : 2 * Fintype.card F.ConnectedComponent ≤ Fintype.card U)
    (k : ℕ) (hk : 1 ≤ k) : IsCommon (apexGraph F k) := by
  classical
  let q := Fintype.card F.ConnectedComponent
  let H := apexGraph F k
  let e := H.edgeFinset.card
  let d := e-q
  let C := (2 : ℝ)^(1-(q : ℤ))
  let M := (2 : ℝ)^(1-(e : ℤ))
  have h₁ := forest_euler F hF
  have h₂ := apex_edges F k
  have hqe : q ≤ e := by dsimp [e,H,q]; omega
  have limitValue : C*((1:ℝ)/2)^d = M := by
    dsimp [C,d,M]
    rw [one_div, inv_pow, ← zpow_natCast (2 : ℝ) (e-q), ← zpow_neg, ← zpow_add₀ (by norm_num),
      Nat.cast_sub hqe]
    congr 1
    ring
  have hlim : Tendsto (fun N : ℕ => C * (((1 - 1/(N : ℝ))^2/2)^d)) atTop (𝓝 M) := by
    rw [← limitValue]
    simpa using (tendsto_const_nhds (x := C)).mul
      (((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat).pow 2).div_const 2).pow d)
  apply common_of_homDensity
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  have htwo := eventually_atTop.mpr (two_colour_proved F hF hq hn k hk (ε/2) hhalf)
  filter_upwards [htwo, hlim.eventually (lt_mem_nhds (show M-ε/2 < M by linarith)),
      eventually_ge_atTop 1] with N htwoN hnear hN
  intro G
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hpath := goodman_path_lower G
  simp only [Fintype.card_fin] at hpath
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpath d) hC
  change M-ε/2 < C*(((1-1/(N : ℝ))^2/2)^d) at hnear
  have htwo' : C*(homDensity P2 G + homDensity P2 Gᶜ)^d - ε/2 ≤
      homDensity H G + homDensity H Gᶜ := htwoN G
  change M - ε ≤ homDensity H G + homDensity H Gᶜ
  linarith

end TreeApicesCommonality
