import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries
namespace HannaCongruence

noncomputable section

def reduce16 : PowerSeries ℤ →+* PowerSeries (ZMod 16) := PowerSeries.map (Int.castRingHom _)

def reduce2 : PowerSeries ℤ →+* PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom _)

lemma frobenius_mod2 (F : PowerSeries ℤ) :
    reduce2 (F^2) = reduce2 (F.expand 2 (by decide)) := by
  unfold reduce2
  rw [map_pow,map_expand]
  simpa using (FiniteField.PowerSeries.expand_card (PowerSeries.map (Int.castRingHom (ZMod 2)) F)).symm

lemma twice_factor (F : PowerSeries ℤ) :
    ∃ G : PowerSeries ℤ, F^2 = F.expand 2 (by decide) + C 2 * G := by
  have hd (n : ℕ) : (2:ℤ) ∣ coeff n (F^2-F.expand 2 (by decide)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h := congrArg (coeff n) (frobenius_mod2 F)
    simp only [reduce2,coeff_map] at h
    change ((coeff n (F^2):ℤ):ZMod 2) = ((coeff n (F.expand 2 (by decide)):ℤ):ZMod 2) at h
    simp [h]
  let G := PowerSeries.mk fun n => coeff n (F^2-F.expand 2 (by decide)) / 2
  refine ⟨G,?_⟩
  ext n
  simp only [map_add,coeff_C_mul,G,coeff_mk]
  have hh := Int.ediv_mul_cancel (hd n)
  simp only [map_sub] at hh
  change (coeff n (F^2)) = coeff n (F.expand 2 (by decide)) + 2 * ((coeff n (F^2)-coeff n (F.expand 2 (by decide)))/2)
  omega

lemma mod16_sixteen (F : PowerSeries ℤ) :
    reduce16 (F^16) = reduce16 ((F.expand 2 (by decide))^8) := by
  obtain ⟨G,hG⟩ := twice_factor F
  have h : (F^2)^8 = (F.expand 2 (by decide)+C 2*G)^8 := congrArg (fun A => A^8) hG
  rw [← pow_mul] at h
  change F^16 = _ at h
  rw [h]
  simp only [map_pow,map_add,map_mul,reduce16, map_C]
  change (_ + (2 : PowerSeries (ZMod 16)) * _) ^ 8 = _
  have h16 : (16 : PowerSeries (ZMod 16)) = 0 := by
    have he : (16 : ZMod 16) = 0 := by decide
    exact map_natCast (C : ZMod 16 →+* PowerSeries (ZMod 16)) 16 ▸ congrArg C he |>.trans (map_zero C)
  let x := reduce16 (F.expand 2 (by decide))
  let y := reduce16 G
  change (x+2*y)^8=x^8
  linear_combination (x^7*y+7*x^6*y^2+28*x^5*y^3+70*x^4*y^4+112*x^3*y^5+112*x^2*y^6+64*x*y^7+16*y^8) * h16

lemma dyadic_mod16 (F : PowerSeries ℤ) (n : ℕ) :
    reduce16 (F^(2^(n+3))) = reduce16 ((F.expand (2^n) (pow_ne_zero _ (by decide)))^8) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [show n+1+3=n+3+1 by omega,pow_succ,pow_mul,map_pow,ih]
    rw [← map_pow,← pow_mul]
    change reduce16 ((F.expand (2^n) _) ^16) = _
    rw [mod16_sixteen]
    have he : (F.expand (2^n) (pow_ne_zero _ (by decide))).expand 2 (by decide) =
        F.expand (2^(n+1)) (pow_ne_zero _ (by decide)) := by
      rw [← PowerSeries.expand_mul]
      apply congrArg (fun f : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ => f F)
      ext1 i
      simp [pow_succ, Nat.mul_comm 2 (2^n)]
    rw [he]

end
end HannaCongruence
