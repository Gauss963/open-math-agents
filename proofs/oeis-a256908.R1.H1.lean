import OMAReductions.R_oeis_a256908_R1

-- Step oeis-a256908.R1.H1: hypothesis H1 of reduction oeis-a256908.R1
-- Credit: @Gauss963
-- H1 := ∀ ε : ℝ, 0<ε → ∃ B : ℕ, ∀ n≥B, a n≠n → (a n:ℝ)/n<ε

theorem OMA.solution : OMA.R_oeis_a256908_R1.H1 := by
  exact OMA.R_oeis_a256908_R1.first_hypothesis

