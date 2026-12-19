import BinomialSum
import Mathlib.Algebra.Ring.GeomSum

open PowerSeries
namespace HannaCongruence

def IsGF (D : PowerSeries ℚ) : Prop :=
  constantCoeff D = 1 ∧
      ∀ r : ℕ, 1 < r →
        coeff (r - 1) ((1 + C ((r : ℚ) + 1) * X * D) ^ r * (D ^ r)⁻¹) =
            (r : ℚ) * ((r : ℚ) + 2) ^ (r - 2)

lemma A_isGF : IsGF A := by
  refine ⟨A_zero,?_⟩
  intro r hr
  obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
  have h := defining_sum (k+1)
  have hs := hanna_sum k
  push_cast at h
  rw [show (k:ℚ)+1+2=(k:ℚ)+3 by ring] at h
  rw [hs] at h
  rw [show k+2-1=k+1 by omega,show k+2-2=k by omega]
  push_cast
  rw [show (k:ℚ)+2+1=(k:ℚ)+3 by ring,show (k:ℚ)+2+2=(k:ℚ)+4 by ring]
  simpa only [add_assoc, show (1:ℚ)+1=2 by norm_num] using h


lemma gf_pow (D : PowerSeries ℚ) (hD : constantCoeff D = 1) (r : ℕ) :
    (1+C ((r:ℚ)+1)*X*D)^r * (D^r)⁻¹ =
      (D⁻¹ + C ((r:ℚ)+1)*X)^r := by
  rw [← PowerSeries.inv_pow,← mul_pow]
  congr 1
  rw [add_mul,one_mul,mul_assoc,PowerSeries.mul_inv_cancel D (by rw [hD]; decide),mul_one]

lemma coeff_mul_first (D E : PowerSeries ℚ) (n : ℕ)
    (hD : ∀ j<n, coeff j D=0) : coeff n (D*E) = coeff n D * constantCoeff E := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
  have hz : (∑ x ∈ Finset.range n, coeff x D * coeff (n-x) E) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hD j (Finset.mem_range.mp hj),zero_mul]
  simp only [hz,zero_add,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]

lemma coeff_pow_diff (D E : PowerSeries ℚ) (n r : ℕ)
    (hD : constantCoeff D=1) (hE : constantCoeff E=1)
    (h : ∀ j<n, coeff j D=coeff j E) :
    coeff n (D^r-E^r) = (r:ℚ)*(coeff n D-coeff n E) := by
  let S := ∑ j ∈ Finset.range r, D^j*E^(r-1-j)
  have hs : (D-E)*S = D^r-E^r := (Commute.all D E).mul_geom_sum₂ r
  have hc : constantCoeff S=(r:ℚ) := by simp [S,hD,hE]
  rw [← hs,coeff_mul_first _ _ _ (by intro j hj; simp [h j hj]),hc,map_sub,mul_comm]

lemma GF_unique (D E : PowerSeries ℚ) (hD : IsGF D) (hE : IsGF E) : D=E := by
  have h : D⁻¹=E⁻¹ := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n=0
      · subst n
        simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,hD.1,hE.1]
      · let Q := C ((n:ℚ)+2)*X
        have hconst (P : PowerSeries ℚ) (hp : constantCoeff P = 1) :
            constantCoeff (P⁻¹+Q)=1 := by simp [Q,constantCoeff_inv,hp]
        have hd := hD.2 (n+1) (by omega)
        have he := hE.2 (n+1) (by omega)
        rw [gf_pow D hD.1] at hd
        rw [gf_pow E hE.1] at he
        have heq : coeff n ((D⁻¹+Q)^(n+1)) = coeff n ((E⁻¹+Q)^(n+1)) := by
          have hconf : C (((n+1:ℕ):ℚ)+1) = C ((n:ℚ)+2) := by congr 1; push_cast; ring
          rw [Nat.add_sub_cancel,hconf] at hd he
          exact hd.trans he.symm
        have hdiff := coeff_pow_diff (D⁻¹+Q) (E⁻¹+Q) n (n+1)
          (hconst D hD.1) (hconst E hE.1) (by intro j hj; simp only [map_add,ih j hj])
        rw [map_sub,heq,sub_self,map_add,map_add,add_sub_add_right_eq_sub] at hdiff
        have hzero := (mul_eq_zero.mp hdiff.symm).resolve_left (by positivity)
        exact sub_eq_zero.mp hzero
  calc
    D = D*(E⁻¹*E) := by rw [PowerSeries.inv_mul_cancel E (by rw [hE.1]; decide),mul_one]
    _ = E := by rw [← h,← mul_assoc,PowerSeries.mul_inv_cancel D (by rw [hD.1]; decide),one_mul]

end HannaCongruence
