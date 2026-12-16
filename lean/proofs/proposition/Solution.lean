import Target
import QuantitativeBound

open scoped Classical

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  refine ⟨2*((r:ℝ)+1),by positivity,?_⟩
  intro N m E uniform K hK degree
  dsimp
  intro h
  let D := Finset.univ.sup fun p : Fin N × Fin N =>
    if p.1 ≠ p.2 then (Finset.univ.filter fun i => p.1 ∈ E i ∧ p.2 ∈ E i).card else 0
  let M := Finset.univ.filter fun S : Finset (Fin m) =>
    ∀ v : Fin N, ∃! i, i ∈ S ∧ v ∈ E i
  have dEq : LabeledMatching.codegree E = D := by
    unfold LabeledMatching.codegree D
    apply congrArg (Finset.univ.sup : (Fin N × Fin N → ℕ) → ℕ)
    funext p
    by_cases hne : p.1 ≠ p.2 <;> simp [hne]
  have mEq : LabeledMatching.matchings E = M := by
    ext S
    simp [LabeledMatching.matchings,LabeledMatching.Perfect,M]
  change (1+(r.choose 2:ℝ)*D)/K ≤ 1/2 at h
  change (M.card : ℝ) ≤ _
  have hg := LabeledMatching.quantitative_bound r hr N m E uniform K hK degree
    ((1+(r.choose 2:ℝ)*D)/K) (by rw [dEq]) h
  rwa [mEq] at hg
