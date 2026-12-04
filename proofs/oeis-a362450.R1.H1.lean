import OMAReductions.R_oeis_a362450_R1

-- Step oeis-a362450.R1.H1: hypothesis H1 of reduction oeis-a362450.R1
-- Credit: @Gauss963
-- H1 := ∀ n : ℕ, n ≤ 8 → T n 0 ≤ 1

open OMA.S_oeis_a362450

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  have certificate : ∀ n : Fin 9, T n.val 0 ≤ 1 := by
    decide +kernel
  intro n hn
  exact certificate ⟨n, by omega⟩

