import Identity

open PowerSeries
namespace HannaCongruence

lemma choose_succ_weight (r j : ℕ) (hj : j ≤ r) :
    ((j:ℚ)+1)*((r+1).choose (j+1):ℚ) = ((r:ℚ)+1)*(r.choose j:ℚ) := by
  have h := weighted_choose r j hj
  have hs : (r+1).choose (r-j) = (r+1).choose (j+1) := by
    rw [← show (r+1)-(j+1)=r-j by omega, Nat.choose_symm (by omega : j+1 ≤ r+1)]
  rw [hs] at h
  linarith only [h, mul_comm ((j:ℚ)+1) ((r+1).choose (j+1):ℚ)]

lemma binomial_sum (r : ℕ) (v u : ℚ) :
    (∑ j ∈ Finset.range (r+1), v^j*u^(r-j)*(r.choose j:ℚ))=(v+u)^r := by
  rw [add_pow]

lemma weighted_sum (r : ℕ) (v u : ℚ) :
    (∑ j ∈ Finset.range (r+2), (j:ℚ)*v^j*u^(r+1-j)*((r+1).choose j:ℚ)) =
      ((r:ℚ)+1)*v*(v+u)^r := by
  rw [Finset.sum_range_succ',← binomial_sum r v u,Finset.mul_sum]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.cast_succ,pow_succ,show r+1-(j+1)=r-j by omega]
  calc
    _ = (((j:ℚ)+1)*((r+1).choose (j+1):ℚ))*v^j*v*u^(r-j) := by ring
    _ = _ := by rw [choose_succ_weight r j hj']; ring

lemma hanna_sum (r : ℕ) :
    (∑ j ∈ Finset.range (r+2), (b j:ℚ)*((r+1).choose j:ℚ)*((r:ℚ)+3)^(r+1-j)) =
      ((r:ℚ)+4)^r := by
  let u : ℚ := (r:ℚ)+3
  change (∑ j ∈ Finset.range (r+2), (b j:ℚ)*((r+1).choose j:ℚ)*u^(r+1-j)) = _
  have hb (j : ℕ) : (3:ℚ)*(b j:ℚ) = 1-(j:ℚ)+((j:ℚ)+2)*(-2)^j := by exact_mod_cast b_integral j
  apply mul_left_cancel₀ (show (3:ℚ) ≠ 0 by decide)
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (r+2),
        ((1:ℚ)^j*u^(r+1-j)*((r+1).choose j:ℚ) -
        (j:ℚ)*(1:ℚ)^j*u^(r+1-j)*((r+1).choose j:ℚ) +
        (j:ℚ)*(-2)^j*u^(r+1-j)*((r+1).choose j:ℚ) +
        2*((-2:ℚ)^j*u^(r+1-j)*((r+1).choose j:ℚ))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← mul_assoc,hb,one_pow]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        binomial_sum, weighted_sum]
      rw [pow_succ (1+u),pow_succ (-2+u)]
      dsimp [u]
      ring

end HannaCongruence
