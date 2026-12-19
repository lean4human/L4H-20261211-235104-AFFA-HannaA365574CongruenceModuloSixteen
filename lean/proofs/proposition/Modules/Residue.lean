import FiniteCert

open PowerSeries
namespace HannaCongruence

lemma pow_B (n : ℕ) (hn : 1 ≤ n) : F^(n-1) = F^n * B := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [Nat.add_sub_cancel,pow_succ,mul_assoc,mul_comm F B,BF,mul_one]

lemma dyadic_convolute (d : ℕ) (hd : d ≠ 0) (N : ℕ) :
    coeff N ((reduce16 (F^8)).expand d hd * reduce16 B) =
      ∑ j ∈ Finset.range (N/d+1), coeff j (reduce16 (F^8)) * b16 (N-d*j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, coeff_reduceB, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i => i/d) (fun j => d*j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hi.1))
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp (Nat.le_of_lt_succ hj)), dvd_mul_right d j⟩
  · intro i hi
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
  · intro j _
    exact Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hd)
  · intro i hi
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2]

lemma dyadic_coeff (k : ℕ) :
    coeff (2^(k+3)-2) (reduce16 (F^(2^(k+3)-1))) =
      ∑ j ∈ Finset.range ((2^(k+3)-2)/(2^k)+1),
        coeff j (reduce16 (F^8)) * b16 (2^(k+3)-2-(2^k)*j) := by
  have hp : 1 ≤ (2:ℕ)^(k+3) := Nat.one_le_pow _ _ (by decide)
  rw [pow_B _ hp,map_mul,dyadic_mod16,← map_pow]
  simp only [reduce16, map_expand]
  exact dyadic_convolute _ (pow_ne_zero _ (by decide)) _


lemma residue_small : coeff 2 (reduce16 (F^3)) = 9 := by
  rw [show (3:ℕ)=4-1 by decide,pow_B 4 (by decide),map_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_reduceB,coeff_reduceF4,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,Nat.reduceSub,sq2_0,sq2_1,sq2_2]
  unfold b16 b
  decide

lemma residue_main (k : ℕ) :
    coeff (2^(k+3)-2) (reduce16 (F^(2^(k+3)-1)))= (if k=0 then 5 else 13) := by
  rw [dyadic_coeff]
  by_cases hk : k < 4
  · interval_cases k <;>
      (norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceSub,Nat.reduceDiv,Finset.sum_range_succ,Finset.sum_range_zero,zero_add, coeff_reduceF8,sq3_0,sq3_1,sq3_2,sq3_3,sq3_4,sq3_5,sq3_6,sq3_7]; unfold b16 b; decide)
  · rw [ite_eq_right (by omega : k ≠ 0)]
    have hd : 16 ≤ (2:ℕ)^k := by
      calc
        16 = 2^4 := by decide
        _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 16 ∣ (2:ℕ)^k := by
      obtain ⟨l,hl⟩ : ∃ l, k=4+l := ⟨k-4,by omega⟩
      rw [hl,pow_add]
      exact dvd_mul_right 16 _
    let d := (2:ℕ)^k
    change 16 ≤ d at hd
    change 16 ∣ d at hm
    rw [pow_add]
    change (∑ j ∈ Finset.range ((d*8-2)/d+1),
      coeff j (reduce16 (F^8))*b16 (d*8-2-d*j)) = _
    have hdiv : (d*8-2)/d = 7 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    rw [hdiv]
    have hb : ∀ j ∈ Finset.range (7+1), b16 (d*8-2-d*j) = 1 := by
      intro j hj
      have hj' : j ≤ 7 := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hle : d*j ≤ d*7 := Nat.mul_le_mul_left d hj'
      have h : 4 ≤ d*8-2-d*j := by omega
      have hmod : (d*8-2-d*j)%16 = 14 := by
        obtain ⟨l,hl⟩ := hm
        have hl' : 1 ≤ l := by omega
        rw [hl]
        have he : 16*l*8-2-16*l*j = 16*(l*(8-j)-1)+14 := by
          have hh : l*j ≤ l*7 := Nat.mul_le_mul_left l hj'
          rw [Nat.mul_sub_left_distrib, Nat.mul_assoc 16 l j, Nat.mul_sub_left_distrib]
          omega
        rw [he]
        omega
      exact b_mod16 h hmod
    calc
      _ = ∑ j ∈ Finset.range (7+1), low8 j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hb j hj,mul_one,low8_correct (Finset.mem_range.mp hj)]
      _ = 13 := by
        norm_num [Finset.sum_range_succ,low8]
        decide

end HannaCongruence
