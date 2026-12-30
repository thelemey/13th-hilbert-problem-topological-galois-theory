import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! Записка 27, §2, лемма 3. Алгебраическая замена перехода к 3-адическому
логарифму. Алгебра A может быть некоммутативной. -/
namespace Septic.Congruence
open scoped Pointwise
variable {A : Type} [Ring A] [Algebra ℚ A] {b : A} {R : Subalgebra ℚ A}

theorem divide {r : ℤ} (hr : r ≠ 0) (h : r • b ∈ R) : b ∈ R := by
  have hn : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have he : (r : ℚ) • b ∈ R := by rwa [Int.cast_smul_eq_zsmul]
  simpa only [inv_smul_smul₀ hn] using R.toSubmodule.smul_mem (r : ℚ)⁻¹ he

theorem approx {c : A} (hc : c ∈ Algebra.adjoin ℤ {b}) (hb : b + 3*c ∈ R)
    {x : A} (hx : x ∈ Algebra.adjoin ℤ {b}) :
    ∃ y ∈ Algebra.adjoin ℤ {b}, x + 3*y ∈ R := by
  let P := Algebra.adjoin ℤ {b}
  have h3 : (3 : A) ∈ P := by simp
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact ⟨c,hc,by rwa [Set.mem_singleton_iff.mp hz]⟩
  | algebraMap a =>
    exact ⟨0,zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,hx⟩ := hx
    obtain ⟨q,hq,hy⟩ := hy
    refine ⟨p+q,add_mem hp hq,?_⟩
    rw [mul_add,add_add_add_comm]
    exact add_mem hx hy
  | mul x y h₁ h₂ hx hy =>
    obtain ⟨p,hp,hx⟩ := hx
    obtain ⟨q,hq,hy⟩ := hy
    refine ⟨p*y+x*q+3*p*q,
      add_mem (add_mem (mul_mem hp h₂) (mul_mem h₁ hq)) (mul_mem (mul_mem h3 hp) hq),?_⟩
    rw [show x*y+3*(p*y+x*q+3*p*q) = (x+3*p)*(y+3*q) by noncomm_ring]
    exact mul_mem hx hy

theorem recover (hi : IsIntegral ℤ b) {c : A} (hc : c ∈ Algebra.adjoin ℤ {b})
    (hb : b + 3*c ∈ R) : b ∈ R := by
  let I := Ideal.span ({3} : Set ℤ)
  let P := (Algebra.adjoin ℤ {b}).toSubmodule
  let N := (R.restrictScalars ℤ).toSubmodule
  have hle : P ≤ N ⊔ I • P := by
    intro x hx
    obtain ⟨y,hy,he⟩ := approx hc hb hx
    refine Submodule.mem_sup.mpr ⟨x + 3*y,he,(-3 : ℤ) • y,?_,?_⟩
    · exact Submodule.smul_mem_smul (show (-3 : ℤ) ∈ I from
        I.neg_mem (Ideal.subset_span (Set.mem_singleton _))) hy
    rw [zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat,neg_mul,add_neg_cancel_right]
  obtain ⟨r,hr,hN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    hi.fg_adjoin_singleton (le_refl P) hle
  have hne : r ≠ 0 := by
    have hd : (3 : ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    rintro rfl
    norm_num at hd
  apply divide hne
  exact hN (Submodule.smul_mem_pointwise_smul b r P (Algebra.subset_adjoin rfl))

end Septic.Congruence
