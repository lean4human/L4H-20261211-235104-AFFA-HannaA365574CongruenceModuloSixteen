import Residue

open PowerSeries
namespace HannaCongruence
noncomputable section

def rmap : PowerSeries ℤ →+* PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ)

lemma xB_coeff_one : coeff 1 (X*B) = 1 := by
  rw [show (1:ℕ)=0+1 by decide,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,B_zero]

def U : PowerSeries ℤ := (X*B).substInvOfIsUnit (xB_coeff_one ▸ isUnit_one)

lemma U_zero : constantCoeff U = 0 := by simp [U]

lemma xB_subst_U : (X*B).subst U = X := by
  unfold U
  apply subst_substInvOfIsUnit_right
  simp

def AInt : PowerSeries ℤ := mk fun n => coeff (n+1) U

lemma U_eq : U = X*AInt := by
  simpa [U_zero,AInt] using eq_X_mul_shift_add_const U

lemma AInt_zero : constantCoeff AInt = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  rw [AInt, coeff_mk]
  change coeff 1 U = 1
  have h := congrArg (coeff 1) xB_subst_U
  rw [subst_mul (HasSubst.of_constantCoeff_zero' U_zero), subst_X (HasSubst.of_constantCoeff_zero' U_zero),
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hc : constantCoeff (B.subst U) = 1 := (constantCoeff_subst_of_constantCoeff_zero U_zero B).trans B_zero
  simpa [Finset.sum_range_succ, U_zero, hc] using h

def A : PowerSeries ℚ := rmap AInt

lemma A_zero : constantCoeff A = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (PowerSeries.map (Int.castRingHom ℚ) AInt) = 1
  rw [coeff_map,coeff_zero_eq_constantCoeff_apply,AInt_zero,map_one]

lemma rmap_X : rmap X = X := by simp [rmap]
lemma rmap_subst {D : PowerSeries ℤ} (hD : constantCoeff D = 0) (P : PowerSeries ℤ) :
    rmap (P.subst D) = (rmap P).subst (rmap D) := by
  apply map_subst (HasSubst.of_constantCoeff_zero' hD)

lemma rmap_U_zero : constantCoeff (rmap U) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (PowerSeries.map (Int.castRingHom ℚ) U) = 0
  rw [coeff_map,coeff_zero_eq_constantCoeff_apply,U_zero,map_zero]

lemma A_lagrange (n : ℕ) : ((n:ℤ)+1) * coeff n AInt = coeff n (F^(n+1)) := by
  have hu : rmap U = X*A := by simp [A,U_eq,map_mul,rmap_X]
  have hB : rmap U * (rmap B).subst (rmap U) = X := by
    have h := congrArg rmap xB_subst_U
    simpa only [rmap_subst U_zero,map_mul,rmap_X,subst_mul (HasSubst.of_constantCoeff_zero' rmap_U_zero),subst_X (HasSubst.of_constantCoeff_zero' rmap_U_zero)] using h
  have hF : (rmap F).subst (rmap U)*(rmap B).subst (rmap U)=1 := by
    rw [← subst_mul (HasSubst.of_constantCoeff_zero' rmap_U_zero),← map_mul,mul_comm F B,BF,map_one]
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' rmap_U_zero), map_one]
  have hl := cbbLagrange (rmap U) A ((rmap B).subst (rmap U)) (rmap F) rmap_U_zero hu hB hF n 0
  simp only [Nat.cast_zero, zero_add, pow_one, one_div] at hl
  rw [inv_mul_eq_div, eq_div_iff (by positivity)] at hl
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hr : ∀ P : PowerSeries ℤ, (coeff n) (rmap P) = ((coeff n P : ℤ) : ℚ) := fun P => coeff_map _ _ P
  rw [← hr,← hr,map_pow]
  exact mul_comm _ _ |>.trans hl

end
end HannaCongruence
