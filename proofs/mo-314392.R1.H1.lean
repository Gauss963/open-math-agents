import OMAReductions.R_mo_314392_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_314392_R1.H1 := by
  classical
  intro k a _
  let largePrimes : Set ℕ := {p | p.Prime ∧ 2 * k + 1 < p}
  have hinf : largePrimes.Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro b
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (max b (2 * k + 1) + 1)
    exact ⟨p, ⟨hp, by omega⟩, by omega⟩
  let primes := hinf.natEmbedding largePrimes
  let p (j : Fin (k + 1)) : ℕ := (primes j.val).val
  have hp (j : Fin (k + 1)) : (p j).Prime := (primes j.val).property.1
  have hlarge (j : Fin (k + 1)) : 2 * k + 1 < p j := (primes j.val).property.2
  have hinj : Function.Injective p := by
    intro i j h
    exact Fin.ext (primes.injective (Subtype.ext h))
  let D (j : Fin (k + 1)) := p j ^ (a j - 1)
  let Q (j : Fin (k + 1)) := D j * p j
  let r (j : Fin (k + 1)) := D j * (k + 1) - j.val
  have hD (j : Fin (k + 1)) : 0 < D j := pow_pos (hp j).pos _
  have hQ (j : Fin (k + 1)) : 0 < Q j := Nat.mul_pos (hD j) (hp j).pos
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin (k + 1))))
      (fun i j => (Q i).Coprime (Q j)) := by
    intro i _ j _ hij
    simpa only [Q, D, ← pow_succ] using
      ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow
        (a i - 1 + 1) (a j - 1 + 1)
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset r Q Finset.univ
    (fun i _ => (hQ i).ne') hpair
  have hshift (j : Fin (k + 1)) : s + j.val ≡ D j * (k + 1) [MOD Q j] := by
    have hj := (hs j (Finset.mem_univ j)).add_right j.val
    have hle : j.val ≤ D j * (k + 1) := by
      have h := Nat.mul_le_mul_right (k + 1) (show 1 ≤ D j from hD j)
      simp only [one_mul] at h
      exact j.isLt.le.trans h
    simpa only [r, Nat.sub_add_cancel hle] using hj
  have hDdvd (j : Fin (k + 1)) : D j ∣ s + j.val :=
    Nat.modEq_zero_iff_dvd.mp (((hshift j).of_dvd (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  let M := ∏ j, Q j
  have hM : 0 < M := Finset.prod_pos fun j _ => hQ j
  have hDM (j : Fin (k + 1)) : D j ∣ M :=
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem Q (Finset.mem_univ j))
  let c (j : Fin (k + 1)) := (s + j.val) / D j
  let m (j : Fin (k + 1)) := M / D j
  have hc (j : Fin (k + 1)) : D j * c j = s + j.val := Nat.mul_div_cancel' (hDdvd j)
  refine ⟨s, M, p, c, m, fun j => ⟨hp j, ?_, hc j, Nat.mul_div_cancel' (hDM j)⟩, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd hM (hDM j)) (hD j)
  intro j
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  have hi : ¬ p i ∣ c j := by
    intro hd
    by_cases hij : i = j
    · subst i
      have he := hshift j
      rw [← hc j] at he
      have he' := Nat.ModEq.mul_left_cancel' (hD j).ne' he
      exact (not_le_of_gt (by have := hlarge j; omega : k + 1 < p j))
        (Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp
          (he'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))))
    · have hzero : s + j.val ≡ 0 [MOD p i] := Nat.modEq_zero_iff_dvd.mpr
        (by rw [← hc j]; exact dvd_mul_of_dvd_right hd _)
      have he := ((hshift i).of_dvd (dvd_mul_left (p i) (D i))).add_right j.val
      have he' : i.val ≡ D i * (k + 1) + j.val [MOD p i] := by
        have he0 := hzero.add_right i.val
        rw [Nat.add_right_comm] at he0
        simpa only [Nat.zero_add] using he0.symm.trans he
      have hi' : i.val < p i := (i.isLt).trans_le (by have := hlarge i; omega)
      have hj' : j.val < p i := (j.isLt).trans_le (by have := hlarge i; omega)
      by_cases ha : a i - 1 = 0
      · have hd1 : D i = 1 := by simp [D, ha]
        have hsmall : k + 1 + j.val < p i := by have := hlarge i; have := j.isLt; omega
        have hbound := i.isLt
        rw [hd1, one_mul, Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hsmall] at he'
        omega
      · have hdiv : p i ∣ D i * (k + 1) :=
          (dvd_pow_self (p i) ha).trans (dvd_mul_right _ _)
        have he'' := he'.trans ((Nat.modEq_zero_iff_dvd.mpr hdiv).add_right j.val)
        rw [Nat.zero_add, Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at he''
        exact hij (Fin.ext he'')
  simpa only [Q, D, ← pow_succ] using ((hp i).coprime_iff_not_dvd.mpr hi).symm.pow_right
    (a i - 1 + 1)
