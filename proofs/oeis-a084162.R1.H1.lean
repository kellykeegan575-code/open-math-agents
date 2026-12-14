import OMAReductions.R_oeis_a084162_R1

-- Credit: @kellykeegan575-code
-- The base-three logarithm comparison also holds at zero.
open Real OMA.S_oeis_a084162

theorem OMA.solution : OMA.R_oeis_a084162_R1.H1 := by
  rintro ⟨h, tail⟩
  refine ⟨fun n => ?_, tail⟩
  have bound : (Nat.log 3 (endPrime n) : ℝ) ≤ log (endPrime n) := by
    refine (natLog_le_logb _ _).trans (div_le_self (log_natCast_nonneg _) ?_)
    rw [le_log_iff_exp_le (by positivity)]
    norm_num
    linarith [exp_one_lt_d9]
  exact lt_of_lt_of_le (by exact_mod_cast h n :
    (a n : ℝ) < 2 * (Nat.log 3 (endPrime n) : ℝ) ^ 2) (by gcongr)
