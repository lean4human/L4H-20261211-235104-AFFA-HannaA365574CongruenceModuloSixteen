import ACongruence

open PowerSeries
namespace HannaCongruence
noncomputable section

lemma rmap_U_eq : rmap U = X*A := by simp [A,U_eq,map_mul,rmap_X]

lemma inverse_subst : (X*rmap B).subst (rmap U) = X := by
  have h := congrArg rmap xB_subst_U
  simpa only [rmap_subst U_zero,map_mul,rmap_X] using h

lemma substB_inv : (rmap B).subst (rmap U) = A⁻¹ := by
  have h := inverse_subst
  rw [subst_mul (HasSubst.of_constantCoeff_zero' rmap_U_zero),
    subst_X (HasSubst.of_constantCoeff_zero' rmap_U_zero),rmap_U_eq,mul_assoc] at h
  have h' : A*(rmap B).subst (rmap U)=1 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [rmap_U_eq]
    simpa only [mul_one] using h
  calc
    _ = A⁻¹ * (A*(rmap B).subst (rmap U)) := by
      rw [← mul_assoc,PowerSeries.inv_mul_cancel A (by rw [A_zero]; decide),one_mul]
    _ = A⁻¹ := by rw [h',mul_one]

lemma defining_change (r : ℕ) :
    coeff r ((1 + C ((r:ℚ)+2)*X*A)^(r+1)*(A^(r+1))⁻¹) =
      coeff r ((1+C ((r:ℚ)+2)*X)^(r+1)*derivative (X*rmap B)) := by
  let V := rmap U
  let G := (rmap B).subst V
  have hs := HasSubst.of_constantCoeff_zero' rmap_U_zero
  have hVG : V*G=X := by
    have h := inverse_subst
    rw [subst_mul hs,subst_X hs] at h
    exact h
  have hd : (derivative (X*rmap B)).subst V * derivative V = 1 := by
    have h := congrArg (derivative (R := ℚ)) inverse_subst
    rw [derivative_subst hs,derivative_X] at h
    exact h
  have h := cbbChange V G rmap_U_zero hVG
    ((1+C ((r:ℚ)+2)*X)^(r+1)*derivative (X*rmap B)) r
  have he : ((1+C ((r:ℚ)+2)*X)^(r+1)*derivative (X*rmap B)).subst V *
      (derivative V * G^(r+1)) =
      (1+C ((r:ℚ)+2)*X*A)^(r+1)*(A^(r+1))⁻¹ := by
    rw [subst_mul hs,subst_pow hs,subst_add hs,subst_mul hs,subst_C,subst_X hs]
    have ho : (1 : PowerSeries ℚ).subst V = 1 := by
      rw [← coe_substAlgHom hs,map_one]
    rw [ho]
    change ((1+C ((r:ℚ)+2)*V)^(r+1)*(derivative (X*rmap B)).subst V) *
      (derivative V * G^(r+1)) = _
    rw [show V=X*A from rmap_U_eq]
    have hG : G=A⁻¹ := substB_inv
    rw [hG,PowerSeries.inv_pow]
    rw [← mul_assoc, mul_assoc ((1+C ((r:ℚ)+2)*(X*A))^(r+1)), ← show V=X*A from rmap_U_eq,hd,mul_one,mul_assoc]
    rw [show V=X*A from rmap_U_eq]
  rw [he] at h
  exact h

lemma coeff_linear_pow (u : ℚ) (r k : ℕ) (hk : k ≤ r) :
    coeff k ((1+C u*X)^r : PowerSeries ℚ) = (r.choose k : ℚ)*u^k := by
  rw [add_comm,add_pow,map_sum]
  rw [Finset.sum_eq_single k]
  · rw [one_pow,mul_one,mul_pow,← map_pow,mul_comm,coeff_natCast_mul,coeff_C_mul,coeff_X_pow_self]
    ring
  · intro j hj hjk
    rw [one_pow,mul_one,mul_pow,← map_pow,mul_comm,coeff_natCast_mul,coeff_C_mul,
      coeff_X_pow,ite_eq_right (Ne.symm hjk),mul_zero,mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim


lemma weighted_choose (r j : ℕ) (hj : j ≤ r) :
    ((r+1).choose (r-j) : ℚ) * ((j:ℚ)+1) = (r+1:ℚ)*(r.choose j:ℚ) := by
  have h := Nat.choose_mul_succ_eq r (r-j)
  rw [Nat.choose_symm hj,
    show r+1-(r-j)=j+1 by omega] at h
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

lemma coeff_derivB (j : ℕ) :
    coeff j (derivative (X*rmap B)) = ((j:ℚ)+1)*(b j:ℚ) := by
  rw [coeff_derivative,coeff_succ_X_mul,mul_comm]
  change ((j:ℚ)+1)*coeff j (PowerSeries.map (Int.castRingHom ℚ) B) = _
  rw [coeff_map,B,coeff_mk]
  rfl

lemma defining_sum (r : ℕ) :
    coeff r ((1 + C ((r:ℚ)+2)*X*A)^(r+1)*(A^(r+1))⁻¹) =
      ((r:ℚ)+1) * ∑ j ∈ Finset.range (r+1), (b j:ℚ)*(r.choose j:ℚ)*((r:ℚ)+2)^(r-j) := by
  rw [defining_change,mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [coeff_derivB,coeff_linear_pow _ _ _ (by omega)]
  calc
    _ = ((r+1).choose (r-j):ℚ)*((j:ℚ)+1)*(b j:ℚ)*((r:ℚ)+2)^(r-j) := by ring
    _ = _ := by rw [weighted_choose r j hj']; ring

end
end HannaCongruence
