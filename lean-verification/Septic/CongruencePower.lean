import Septic.CongruenceSpan
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Записка 27, §2. Восстановление матрицы из любой положительной степени. -/
namespace Septic.Congruence
variable {A : Type} [Ring A] [Algebra ℚ A] {b : A} {R : Subalgebra ℚ A}

omit [Algebra ℚ A] in
theorem expand (b : A) (n : ℕ) :
    ∃ c ∈ Algebra.adjoin ℤ {b}, (1+3*b)^n = 1+3*((n:A)*b+3*c) := by
  let P := Algebra.adjoin ℤ {b}
  have hb : b ∈ P := Algebra.subset_adjoin rfl
  have h3 : (3 : A) ∈ P := by simp
  induction n with
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨c+((n:A)*b+3*c)*b,
      add_mem hc (mul_mem (add_mem (mul_mem (P.natCast_mem n) hb) (mul_mem h3 hc)) hb),?_⟩
    rw [pow_succ,he,Nat.cast_succ]
    noncomm_ring

theorem recover_prime_to_three (hi : IsIntegral ℤ b) {n : ℕ} (hn : ¬3 ∣ n)
    (h : (1+3*b)^n ∈ R) : b ∈ R := by
  obtain ⟨c,hc,he⟩ := expand b n
  let P := Algebra.adjoin ℤ {b}
  have hb : b ∈ P := Algebra.subset_adjoin rfl
  rw [he] at h
  have h' := R.sub_mem h (one_mem R)
  rw [add_sub_cancel_left] at h'
  have hh : (n:A)*b+3*c ∈ R := by
    apply divide (by decide : (3 : ℤ) ≠ 0)
    simpa only [zsmul_eq_mul,Int.cast_ofNat] using h'
  have hm : n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 := by omega
  rcases hm with hm|hm
  · apply recover hi (c:=((n/3:ℕ):A)*b+c) (add_mem (mul_mem (P.natCast_mem _) hb) hc)
    have ht := congrArg (Nat.cast (R := A)) hm
    rw [ht,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh
    convert hh using 1
    noncomm_ring
  · apply recover hi (c:= -((((n/3:ℕ):A)+1)*b+c))
      (neg_mem (add_mem (mul_mem (add_mem (P.natCast_mem _) (one_mem _)) hb) hc))
    have ht := congrArg (Nat.cast (R := A)) hm
    rw [ht,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hh
    convert R.neg_mem hh using 1
    noncomm_ring

theorem recover_power (n : ℕ) (hn : 0 < n) (hi : IsIntegral ℤ b)
    (h : (1+3*b)^n ∈ R) : b ∈ R := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases hd : 3 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      let P := Algebra.adjoin ℤ {b}
      have hb : b ∈ P := Algebra.subset_adjoin rfl
      have h3 : (3 : A) ∈ P := by simp
      let c := b*b+b*b*b
      have hc : c ∈ P := add_mem (mul_mem hb hb) (mul_mem (mul_mem hb hb) hb)
      let d := 3*(b+3*c)
      have hd' : d ∈ P := mul_mem h3 (add_mem hb (mul_mem h3 hc))
      have he : (1+3*b)^3 = 1+3*d := by unfold d c; noncomm_ring
      rw [pow_mul,he] at h
      have hh := ih m (by omega) (by omega)
        (IsIntegral.of_mem_of_fg P hi.fg_adjoin_singleton d hd') h
      apply recover hi hc
      apply divide (by decide : (3 : ℤ) ≠ 0)
      simpa only [zsmul_eq_mul,Int.cast_ofNat] using hh
    exact recover_prime_to_three hi hd h

theorem power_adjoin (hi : IsIntegral ℤ b) {n : ℕ} (hn : 0 < n) :
    1+3*b ∈ Algebra.adjoin ℚ {(1+3*b)^n} := by
  let R := Algebra.adjoin ℚ {(1+3*b)^n}
  exact add_mem (one_mem R) (mul_mem (show (3:A) ∈ R by simp)
    (recover_power n hn hi (Algebra.subset_adjoin rfl)))

end Septic.Congruence
