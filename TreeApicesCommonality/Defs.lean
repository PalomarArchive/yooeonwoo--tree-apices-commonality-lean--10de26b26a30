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

end TreeApicesCommonality
