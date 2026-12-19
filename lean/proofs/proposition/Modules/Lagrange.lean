import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/- Adapted from AlyciaBHZ, L4H-20261211-075942-CBB2, proof commit dd960cc791f0fb3e56c192c4bb3bab49aae56b5c. CC BY 4.0. The three general change-of-variables and Lagrange-coefficient lemmas are reused here. -/

open PowerSeries

namespace HannaCongruence

lemma cbbVanishing (U G : PowerSeries ℚ) (he : U * G = X) (n : ℕ) :
    coeff (n + 1) (derivative U * G ^ (n + 1 + 1)) = 0 := by
  have hd := congrArg (derivative (R := ℚ)) he
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at hd
  have h : derivative U * G ^ (n + 1 + 1) =
      G ^ (n + 1) - X * (G ^ n * derivative G) := by
    rw [← he, pow_succ, pow_succ]
    linear_combination G ^ n * G * hd
  rw [h, map_sub, coeff_succ_X_mul, sub_eq_zero]
  have hd' := coeff_derivative (G ^ (n + 1)) n
  rw [derivative_pow, mul_assoc, coeff_natCast_mul, Nat.add_sub_cancel, Nat.cast_succ] at hd'
  apply mul_left_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
  rw [hd', mul_comm]

lemma cbbChange (U G : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (he : U * G = X) (B : PowerSeries ℚ) (n : ℕ) :
    coeff n (B.subst U * (derivative U * G ^ (n + 1))) = coeff n B := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n generalizing B with
  | zero =>
    have hd := congrArg (derivative (R := ℚ)) he
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at hd
    have hdc := congrArg (constantCoeff (R := ℚ)) hd
    simp only [map_add, map_mul, h0, zero_mul, zero_add, map_one] at hdc
    rw [pow_one, mul_comm (derivative U), coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, hdc, mul_one,
      coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_subst_of_constantCoeff_zero h0 B
  | succ n ih =>
    let T : PowerSeries ℚ := mk fun p => coeff (p + 1) B
    have hb : B = X * T + C (constantCoeff B) := eq_X_mul_shift_add_const B
    have hc : (C (constantCoeff B)).subst U = C (constantCoeff B) := subst_C _
    have ht : (U * T.subst U) * (derivative U * G ^ (n + 1 + 1)) =
        X * (T.subst U * (derivative U * G ^ (n + 1))) := by
      rw [← he, pow_succ]
      ring
    conv => lhs; rw [hb, subst_add hs, subst_mul hs, subst_X hs, hc, add_mul,
      ht, map_add, coeff_succ_X_mul, coeff_C_mul, cbbVanishing U G he, mul_zero, add_zero]
    rw [ih]
    exact coeff_mk _ _

lemma cbbLagrange (U A G P : PowerSeries ℚ) (h0 : constantCoeff U = 0)
    (hu : U = X * A) (he : U * G = X) (hp : P.subst U * G = 1) (n s : ℕ) :
    coeff n (A ^ (s + 1)) =
      ((s : ℚ) + 1) / ((n : ℚ) + (s + 1)) * coeff n (P ^ (n + (s + 1))) := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  have h := cbbChange U G h0 he (P ^ (n + (s + 1)) * X ^ s) (n + s)
  rw [coeff_mul_X_pow, subst_mul hs, subst_pow hs, subst_pow hs, subst_X hs,
    ← Nat.add_assoc] at h
  have h1 : P.subst U ^ (n + s + 1) * U ^ s * (derivative U * G ^ (n + s + 1)) =
      U ^ s * derivative U := by
    calc
      _ = (P.subst U * G) ^ (n + s + 1) * (U ^ s * derivative U) := by rw [mul_pow]; ring
      _ = _ := by rw [hp, one_pow, one_mul]
  rw [h1] at h
  have hd := coeff_derivative (U ^ (s + 1)) (n + s)
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, coeff_natCast_mul, h,
    Nat.add_assoc n s 1, hu, mul_pow, mul_comm (X ^ (s + 1)), coeff_mul_X_pow] at hd
  push_cast at hd
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← add_assoc]
  exact hd.symm


end HannaCongruence
