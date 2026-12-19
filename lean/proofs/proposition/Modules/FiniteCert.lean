import SeriesB
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open PowerSeries
namespace HannaCongruence

def b16 (n : ℕ) : ZMod 16 := (b n : ℤ)

lemma coeff_reduceB (n : ℕ) : coeff n (reduce16 B) = b16 n := by
  simp [reduce16,B,b16]

lemma reduceBF : reduce16 B * reduce16 F = 1 := by rw [← map_mul,BF,map_one]

lemma reduceF_eq_inv : reduce16 F = invOfUnit (reduce16 B) 1 := by
  have hB : constantCoeff (reduce16 B) = (1 : (ZMod 16)ˣ) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_reduceB]
    decide
  have hi := mul_invOfUnit (reduce16 B) 1 hB
  calc
    reduce16 F = (invOfUnit (reduce16 B) 1) * (reduce16 B * reduce16 F) := by
      rw [← mul_assoc,mul_comm (invOfUnit (reduce16 B) 1),hi,one_mul]
    _ = _ := by rw [reduceBF,mul_one]

def f16 (n : ℕ) : ZMod 16 :=
  if _h : n = 0 then 1 else
    -∑ j : Fin n, b16 (n-j) * f16 j
termination_by n
decreasing_by exact j.isLt

lemma coeff_reduceF (n : ℕ) : coeff n (reduce16 F) = f16 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [f16, reduceF_eq_inv, coeff_invOfUnit]
    by_cases hn : n = 0
    · simp [hn]
    simp [hn]
    rw [Fin.sum_univ_eq_sum_range (f := fun j => b16 (n-j) * f16 j)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_range_reflect]
    rw [Finset.sum_range_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, lt_self_iff_false,
      ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have he : n - (n-j) = j := by omega
    rw [he,ite_eq_left hjn,coeff_reduceB,← reduceF_eq_inv,ih j hjn]

def convolute (f g : ℕ → ZMod 16) (n : ℕ) : ZMod 16 :=
  ∑ j ∈ Finset.range (n+1), f j * g (n-j)

lemma coeff_convolute (A G : PowerSeries (ZMod 16)) (n : ℕ) :
    coeff n (A*G) = convolute (fun j => coeff j A) (fun j => coeff j G) n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

def square (f : ℕ → ZMod 16) := convolute f f

lemma coeff_square (A : PowerSeries (ZMod 16)) (n : ℕ) :
    coeff n (A^2) = square (fun j => coeff j A) n := by
  rw [pow_two, coeff_convolute]
  rfl

lemma coeff_reduceF4 (n : ℕ) : coeff n (reduce16 (F^4)) = square (square f16) n := by
  rw [map_pow,show (4 : ℕ) = 2*2 by decide,pow_mul,coeff_square]
  congr 1
  funext j
  rw [coeff_square]
  congr 1
  funext k
  apply coeff_reduceF

lemma coeff_reduceF8 (n : ℕ) :
    coeff n (reduce16 (F^8)) = square (square (square f16)) n := by
  rw [show (8 : ℕ) = 4*2 by decide,pow_mul,map_pow,coeff_square]
  congr 1
  funext j
  apply coeff_reduceF4

def low8 (j : ℕ) : ZMod 16 := ([1,0,8,0,12,0,8,0] : List (ZMod 16))[j]?.getD 0

lemma f16_0 : f16 0 = 1 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b]

lemma f16_1 : f16 1 = 2 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0]

lemma f16_2 : f16 2 = 15 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0, f16_1]
  all_goals decide

lemma f16_3 : f16 3 = 2 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0, f16_1, f16_2]
  all_goals decide

lemma f16_4 : f16 4 = 6 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0, f16_1, f16_2, f16_3]
  all_goals decide

lemma f16_5 : f16 5 = 2 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0, f16_1, f16_2, f16_3, f16_4]
  all_goals decide

lemma f16_6 : f16 6 = 0 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0, f16_1, f16_2, f16_3, f16_4, f16_5]
  all_goals decide

lemma f16_7 : f16 7 = 0 := by
  rw [f16]
  norm_num [Fin.sum_univ_succ, b16, b, f16_0, f16_1, f16_2, f16_3, f16_4, f16_5, f16_6]
  all_goals decide

lemma sq1_0 : square f16 0 = 1 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0]
  decide

lemma sq1_1 : square f16 1 = 4 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1]
  decide

lemma sq1_2 : square f16 2 = 2 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1, f16_2]
  decide

lemma sq1_3 : square f16 3 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1, f16_2, f16_3]
  decide

lemma sq1_4 : square f16 4 = 5 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1, f16_2, f16_3, f16_4]
  decide

lemma sq1_5 : square f16 5 = 8 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1, f16_2, f16_3, f16_4, f16_5]
  decide

lemma sq1_6 : square f16 6 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1, f16_2, f16_3, f16_4, f16_5, f16_6]
  decide

lemma sq1_7 : square f16 7 = 4 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, f16_0, f16_1, f16_2, f16_3, f16_4, f16_5, f16_6, f16_7]
  decide

lemma sq2_0 : square (square f16) 0 = 1 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0]
  decide

lemma sq2_1 : square (square f16) 1 = 8 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1]
  decide

lemma sq2_2 : square (square f16) 2 = 4 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1, sq1_2]
  decide

lemma sq2_3 : square (square f16) 3 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1, sq1_2, sq1_3]
  decide

lemma sq2_4 : square (square f16) 4 = 14 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1, sq1_2, sq1_3, sq1_4]
  decide

lemma sq2_5 : square (square f16) 5 = 8 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1, sq1_2, sq1_3, sq1_4, sq1_5]
  decide

lemma sq2_6 : square (square f16) 6 = 4 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1, sq1_2, sq1_3, sq1_4, sq1_5, sq1_6]
  decide

lemma sq2_7 : square (square f16) 7 = 8 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq1_0, sq1_1, sq1_2, sq1_3, sq1_4, sq1_5, sq1_6, sq1_7]
  decide

lemma sq3_0 : square (square (square f16)) 0 = 1 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0]
  decide

lemma sq3_1 : square (square (square f16)) 1 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1]
  decide

lemma sq3_2 : square (square (square f16)) 2 = 8 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1, sq2_2]
  decide

lemma sq3_3 : square (square (square f16)) 3 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1, sq2_2, sq2_3]
  decide

lemma sq3_4 : square (square (square f16)) 4 = 12 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1, sq2_2, sq2_3, sq2_4]
  decide

lemma sq3_5 : square (square (square f16)) 5 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1, sq2_2, sq2_3, sq2_4, sq2_5]
  decide

lemma sq3_6 : square (square (square f16)) 6 = 8 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1, sq2_2, sq2_3, sq2_4, sq2_5, sq2_6]
  decide

lemma sq3_7 : square (square (square f16)) 7 = 0 := by
  rw [square, convolute]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, sq2_0, sq2_1, sq2_2, sq2_3, sq2_4, sq2_5, sq2_6, sq2_7]
  decide

lemma low8_correct {j : ℕ} (hj : j < 8) :
    coeff j (reduce16 (F^8)) = low8 j := by
  rw [coeff_reduceF8]
  interval_cases j <;> simp only [sq3_0,sq3_1,sq3_2,sq3_3,sq3_4,sq3_5,sq3_6,sq3_7] <;> decide

end HannaCongruence
