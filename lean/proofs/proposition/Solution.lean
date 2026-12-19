import Target
import Uniqueness

open PowerSeries HannaCongruence

theorem wishpool_solution : wishpool_target_prop := by
  change (∃ V, IsGF V) ∧ ∀ V, IsGF V → ∀ n : ℕ, 1<n →
    ∃ m : ℤ, coeff (2^n-2) V = (m:ℚ) ∧ Int.ModEq 16 m 3
  refine ⟨⟨A,A_isGF⟩,?_⟩
  intro V hV n hn
  rw [GF_unique V A hV A_isGF]
  refine ⟨coeff (2^n-2) AInt, ?_, A_congruent n hn⟩
  exact coeff_map (Int.castRingHom ℚ) _ _
