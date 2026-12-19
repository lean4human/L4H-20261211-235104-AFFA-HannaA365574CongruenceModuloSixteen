import Lagrange
import ExpandMod
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries
namespace HannaCongruence
noncomputable section

def b (n : ℕ) : ℤ := (1-(n:ℤ)+((n:ℤ)+2)*(-2)^n)/3

lemma b_integral (n : ℕ) : (3:ℤ)*b n = 1-(n:ℤ)+((n:ℤ)+2)*(-2)^n := by
  have h : (3:ℤ) ∣ 1-(n:ℤ)+((n:ℤ)+2)*(-2)^n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    have h₂ : (-2:ZMod 3)=1 := by decide
    rw [h₂,one_pow,mul_one]
    ring_nf
    decide
  unfold b
  rw [mul_comm,Int.ediv_mul_cancel h]

def B : PowerSeries ℤ := PowerSeries.mk b

lemma B_zero : constantCoeff B = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [B,b]

def F : PowerSeries ℤ := invOfUnit B 1

lemma BF : B*F = 1 := mul_invOfUnit _ _ (by simpa using B_zero)

lemma F_zero : constantCoeff F = 1 := by simp [F,constantCoeff_invOfUnit]

lemma b_mod16 {n : ℕ} (hn : 4 ≤ n) (hmod : n %16 = 14) : (b n : ZMod 16) = 1 := by
  have h := congrArg (fun a : ℤ => (a : ZMod 16)) (b_integral n)
  push_cast at h
  have hpow : (-2:ZMod 16)^n = 0 := by
    obtain ⟨k,rfl⟩ : ∃ k, n=4+k := ⟨n-4,by omega⟩
    rw [pow_add,show (-2:ZMod 16)^4=0 by decide,zero_mul]
  rw [hpow,mul_zero,add_zero] at h
  have he : (n : ZMod 16) = 14 := by
    rw [← ZMod.natCast_mod n 16,hmod]
    decide
  rw [he] at h
  have h' := congrArg (fun x : ZMod 16 => 11*x) h
  calc
    (b n : ZMod 16) = 11*(3*(b n : ZMod 16)) := by rw [← mul_assoc,show (11:ZMod 16)*3=1 by decide,one_mul]
    _ = 11*(1-14) := h'
    _ = 1 := by decide

end
end HannaCongruence
