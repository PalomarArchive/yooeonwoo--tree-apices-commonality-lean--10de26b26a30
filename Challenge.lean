module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Homomorphism densities and Ramsey multiplicity

The two colours are a finite simple graph and its complement. Injective maps count
labelled copies, and the normalization uses the number of all vertex maps.
-/

namespace TreeApicesCommonality

/-- Adjoin `k` independent vertices, each adjacent to all the original vertices. -/
def apexGraph {U : Type*} (F : SimpleGraph U) (k : ℕ) : SimpleGraph (U ⊕ Fin k) where
  Adj
    | .inl u, .inl v => F.Adj u v
    | .inr _, .inr _ => False
    | _, _ => True
  symm := ⟨by rintro (u | u) (v | v) h <;> first | exact F.adj_symm h | exact h⟩
  loopless := ⟨by rintro (u | u) <;> first | exact F.loopless.irrefl u | exact id⟩

/-- The number of adjacency-preserving vertex maps. -/
noncomputable def homCount {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  Nat.card {f : U → V // ∀ u v, H.Adj u v → G.Adj (f u) (f v)}

/-- The probability that a uniform vertex map preserves adjacency. -/
noncomputable def homDensity {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) : ℝ :=
  (homCount H G : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card U

/-- The number of labelled copies, counted by injective adjacency-preserving maps. -/
noncomputable def injHomCount {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  Nat.card {f : U ↪ V // ∀ u v, H.Adj u v → G.Adj (f u) (f v)}

/-- The number of labelled copies in the two colours of a complete graph. -/
noncomputable def monoCopyCount {U : Type*} [Fintype U] (H : SimpleGraph U)
    {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ :=
  injHomCount H G + injHomCount H Gᶜ

/-- Every sufficiently large colouring attains the random-colouring lower bound up to ε. -/
def IsCommon {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : SimpleGraph (Fin N),
    (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) - ε ≤
      (monoCopyCount H G : ℝ) / (N : ℝ) ^ Fintype.card U

/-- A single edge. -/
def K2 : SimpleGraph (Fin 2) := ⊤

/-- A triangle. -/
def K3 : SimpleGraph (Fin 3) := ⊤

/-- The two-edge path with centre 1 and endpoints 0 and 2. -/
def P2 : SimpleGraph (Fin 3) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by intro u; simp⟩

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
      (homDensity K3 G) ^ a := by sorry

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
          homDensity H G + homDensity H Gᶜ := by sorry

/-- Chen's Theorem 1.3 for a nonempty forest of average degree at least one. -/
theorem forest_apex_common {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hq : 1 ≤ Fintype.card F.ConnectedComponent)
    (hn : 2 * Fintype.card F.ConnectedComponent ≤ Fintype.card U)
    (k : ℕ) (hk : 1 ≤ k) : IsCommon (apexGraph F k) := by sorry

/-- Chen's Theorem 1.2 for every finite tree, including the one-vertex tree. -/
theorem tree_apex_common {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree)
    (k : ℕ) (hk : 1 ≤ k) : IsCommon (apexGraph T k) := by sorry

/-- The finite random-colouring upper bound for labelled monochromatic copies. -/
theorem ramsey_multiplicity_upper_bound {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (N : ℕ) (hN : 1 ≤ N) :
    ∃ G : SimpleGraph (Fin N), (monoCopyCount H G : ℝ) / (N : ℝ) ^ Fintype.card U ≤
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) := by sorry

end TreeApicesCommonality
