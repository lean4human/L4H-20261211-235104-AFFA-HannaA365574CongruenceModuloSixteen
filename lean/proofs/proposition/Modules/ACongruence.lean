import InverseA

open PowerSeries
namespace HannaCongruence

lemma A_congruent (n : ℕ) (hn : 1<n) : Int.ModEq 16 (coeff (2^n-2) AInt) 3 := by
  have h := A_lagrange (2^n-2)
  have hp : 2 ≤ (2:ℕ)^n := by
    calc
      2 = 2^1 := by decide
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^n-2+1=2^n-1 := by omega
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add,he] at h
  have h16 := congrArg (fun a : ℤ => (a : ZMod 16)) h
  push_cast at h16
  have hr : ((coeff (2^n-2) (F^(2^n-1)) : ℤ) : ZMod 16) =
      coeff (2^n-2) (reduce16 (F^(2^n-1))) := (coeff_map (Int.castRingHom (ZMod 16)) _ _).symm
  rw [hr] at h16
  have hres : ((coeff (2^n-2) AInt : ℤ) : ZMod 16) = 3 := by
    by_cases hs : n < 4
    · interval_cases n
      · change 3 * ((coeff 2 AInt : ℤ) : ZMod 16) = coeff 2 (reduce16 (F^3)) at h16
        rw [residue_small] at h16
        change ((coeff 2 AInt : ℤ) : ZMod 16) = 3
        calc
          _ = 11*(3*((coeff 2 AInt : ℤ) : ZMod 16)) := by rw [← mul_assoc, show (11:ZMod 16)*3=1 by decide,one_mul]
          _ = 3 := by rw [h16]; decide
      · change 7 * ((coeff 6 AInt : ℤ) : ZMod 16) = coeff 6 (reduce16 (F^7)) at h16
        have h0 := residue_main 0
        change coeff 6 (reduce16 (F^7)) = 5 at h0
        rw [h0] at h16
        change ((coeff 6 AInt : ℤ) : ZMod 16) = 3
        calc
          _ = 7*(7*((coeff 6 AInt : ℤ) : ZMod 16)) := by rw [← mul_assoc, show (7:ZMod 16)*7=1 by decide,one_mul]
          _ = 3 := by rw [h16]; decide
    · obtain ⟨k,hk⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
      rw [hk,residue_main,ite_eq_right (by omega : k ≠ 0)] at h16
      have hpow : (((2:ℕ)^(k+3):ℕ) : ZMod 16) = 0 := by
        have hkk : ∃ j, k+3=4+j := ⟨k-1,by omega⟩
        obtain ⟨j,hj⟩ := hkk
        rw [hj,pow_add,Nat.cast_mul,Nat.cast_pow,show ((2:ℕ):ZMod 16)^4=0 by decide,zero_mul]
      have hcast : ((2^(k+3)-1:ℕ) : ZMod 16) = -1 := by
        rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^(k+3) by exact Nat.one_le_pow _ _ (by decide)),hpow,Nat.cast_one,zero_sub]
      rw [hcast,neg_one_mul] at h16
      rw [hk]
      calc
        _ = -(13 : ZMod 16) := by rw [← h16, neg_neg]
        _ = 3 := by decide
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hres

end HannaCongruence
