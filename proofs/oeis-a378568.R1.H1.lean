import OMAReductions.R_oeis_a378568_R1

-- Credit: @kellykeegan575-code
open Real OMA.S_oeis_a378568

theorem OMA.solution : OMA.R_oeis_a378568_R1.H1 := by
  rintro ⟨C, h⟩
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) / log (2 : ℕ))
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n),
    div_mul_eq_mul_div, mul_div_assoc]
  exact le_trans (by exact_mod_cast hn : (a n : ℝ) ≤ C * Nat.log 2 n)
    (mul_le_mul_of_nonneg_left (natLog_le_logb n 2) (by positivity))
