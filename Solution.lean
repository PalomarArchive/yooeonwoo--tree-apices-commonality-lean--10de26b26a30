module

public import TreeApicesCommonality

@[expose] public section

namespace TreeApicesCommonality

open scoped Classical

/-- Chen's one-colour forest inequality on finite hosts. Its edge exponent is a sum of two nonnegative terms. -/
theorem forest_apex_key_inequality {U V : Type*} [Fintype U] [DecidableEq U]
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
      (homDensity K3 G) ^ a :=
  one_colour_proved F hF hq hn k hk G

/-- Finite asymptotic form of Chen's Lemma 3.2 for the two loopless colour classes. -/
theorem forest_apex_two_colour {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hq : 1 ≤ Fintype.card F.ConnectedComponent)
    (hn : 2 * Fintype.card F.ConnectedComponent ≤ Fintype.card U)
    (k : ℕ) (hk : 1 ≤ k) :
    let q := Fintype.card F.ConnectedComponent
    let H := apexGraph F k
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : SimpleGraph (Fin N),
      (2 : ℝ) ^ (1 - (q : ℤ)) *
        (homDensity P2 G + homDensity P2 Gᶜ) ^ (H.edgeFinset.card - q) - ε ≤
          homDensity H G + homDensity H Gᶜ :=
  two_colour_proved F hF hq hn k hk

/-- Chen's Theorem 1.3 for a nonempty forest of average degree at least one. -/
theorem forest_apex_common {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hq : 1 ≤ Fintype.card F.ConnectedComponent)
    (hn : 2 * Fintype.card F.ConnectedComponent ≤ Fintype.card U)
    (k : ℕ) (hk : 1 ≤ k) : IsCommon (apexGraph F k) :=
  forest_common_proved F hF hq hn k hk

/-- Chen's Theorem 1.2 for every finite tree, including the one-vertex tree. -/
theorem tree_apex_common {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree)
    (k : ℕ) (hk : 1 ≤ k) : IsCommon (apexGraph T k) :=
  tree_common_of_forest_case T hT k hk (fun h q n => forest_common_proved T h q n k hk)

/-- The finite random-colouring upper bound for labelled monochromatic copies. -/
theorem ramsey_multiplicity_upper_bound {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (N : ℕ) (hN : 1 ≤ N) :
    ∃ G : SimpleGraph (Fin N), (monoCopyCount H G : ℝ) / (N : ℝ) ^ Fintype.card U ≤
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) :=
  multiplicity_upper_proved H N hN

end TreeApicesCommonality
