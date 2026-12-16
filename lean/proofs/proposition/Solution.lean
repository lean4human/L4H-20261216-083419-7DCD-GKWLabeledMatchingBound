import Target
import EnvelopeIntegral

open scoped Classical

namespace LabeledMatching

open Set MeasureTheory
open scoped Interval

theorem quantitative_bound (r : ℕ) (hr : 3 ≤ r)
    (N m : ℕ) (E : Fin m → Finset (Fin N)) (uniform : ∀ i, (E i).card = r)
    (K : ℝ) (hK : 0 < K) (degree : ∀ v, ((Incident E v).card:ℝ) ≤ K)
    (δ : ℝ) (hδ : δ = (1+(r.choose 2:ℝ)*codegree E)/K) (hδ1 : δ ≤ 1/2) :
    ((matchings E).card : ℝ) ≤ (K / Real.exp (r-1:ℝ))^((N:ℝ)/r) *
      Real.exp ((2*((r:ℝ)+1)) * N * δ^(1/((r:ℝ)-1))) := by
  by_cases hN : N = 0
  · subst N
    have hm : m = 0 := by
      by_contra hm
      let i : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
      have h := uniform i
      have bound := Finset.card_le_univ (E i)
      rw [Fintype.card_fin] at bound
      omega
    subst m
    have one : (matchings E).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    simpa using (show ((matchings E).card:ℝ) ≤ 1 by exact_mod_cast one)
  by_cases exist : (matchings E).Nonempty
  · let B : ℝ := 2*(r.choose 2:ℝ)*codegree E
    have hB : 0 ≤ B := by unfold B; positivity
    have δpos : 0 < δ := by rw [hδ]; positivity
    have mulEq : K*(2*δ) = 2+ B := by
      rw [hδ]
      unfold B
      field_simp
    have ib := envelope_bound r hr K B δ hK hB δpos (by linarith) (by linarith only [mulEq])
    have log := (log_matching_integral E (by omega) (Nat.pos_of_ne_zero hN)
      uniform exist K hK.le degree).trans (mul_le_mul_of_nonneg_left ib (Nat.cast_nonneg N))
    have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
    have castSub : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    rw [castSub] at log
    have cardPos : 0 < ((matchings E).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr exist
    calc
      _ = Real.exp (Real.log (matchings E).card) := (Real.exp_log cardPos).symm
      _ ≤ Real.exp ((N:ℝ)*((Real.log K-((r:ℝ)-1))/(r:ℝ) +
          (2*((r:ℝ)+1))*δ^(1/((r:ℝ)-1)))) := Real.exp_le_exp.mpr log
      _ = _ := by
        rw [Real.rpow_def_of_pos (div_pos hK (Real.exp_pos _))]
        rw [Real.log_div hK.ne' (Real.exp_ne_zero _),Real.log_exp,← Real.exp_add]
        congr 1
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp exist,Finset.card_empty,Nat.cast_zero]
    positivity

end LabeledMatching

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
