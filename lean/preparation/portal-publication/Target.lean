import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)

def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ N m : ℕ, ∀ E : Fin m → Finset (Fin N), (∀ i, (E i).card = r) →
    ∀ K : ℝ, 0 < K →
    (∀ v, ((Finset.univ.filter fun i => v ∈ E i).card : ℝ) ≤ K) →
    let Δ := Finset.univ.sup fun p : Fin N × Fin N =>
      if p.1 ≠ p.2 then (Finset.univ.filter fun i => p.1 ∈ E i ∧ p.2 ∈ E i).card else 0
    let δ := (1 + (Nat.choose r 2 : ℝ) * Δ)/K
    let M := Finset.univ.filter fun S : Finset (Fin m) =>
      ∀ v : Fin N, ∃! i, i ∈ S ∧ v ∈ E i
    δ ≤ 1/2 → (M.card : ℝ) ≤ (K / Real.exp (r-1 : ℝ))^((N:ℝ)/r) *
      Real.exp (C * N * δ^(1/((r:ℝ)-1)))
