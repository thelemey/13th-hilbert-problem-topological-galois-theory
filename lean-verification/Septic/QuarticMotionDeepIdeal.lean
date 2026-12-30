import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-! Записка 62. §8. Разделённость по параметру с общим знаменателем. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {R : Type} [CommRing R] {h q x : R} {I : Ideal R}

def deep (h q : R) : Ideal R where
  carrier := {x | ∀ n : ℕ, h^n ∣ q^n*x}
  zero_mem' := by intro n;rw [mul_zero];exact dvd_zero _
  add_mem' := by
    intro x y hx hy n
    rw [mul_add]
    exact dvd_add (hx n) (hy n)
  smul_mem' := by
    intro a x hx n
    rw [smul_eq_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right (hx n) a

variable [IsDomain R]

theorem deep_step (hh : h ≠ 0) (hx : x ∈ deep h q) :
    ∃ b ∈ deep h q, q*x = h*b := by
  obtain ⟨b,hb⟩ := show h ∣ q*x by simpa using hx 1
  refine ⟨b,?_,hb⟩
  intro n
  obtain ⟨a,ha⟩ := hx (n+1)
  refine ⟨a,mul_left_cancel₀ hh ?_⟩
  rw [pow_succ,pow_succ, mul_assoc,hb] at ha
  convert ha using 1 <;> ring

variable [IsNoetherianRing R]

theorem deep_zero (hh : h ≠ 0) (hi : h ∈ I) (hq : q-1 ∈ I) (hp : I ≠ ⊤)
    (hx : x ∈ deep h q) : x = 0 := by
  have he : deep h q ≤ I • deep h q := by
    intro z hz
    obtain ⟨b,hb,hz'⟩ := deep_step hh hz
    have hu : h*b ∈ I • deep h q := Ideal.mul_mem_mul hi hb
    have hv : (q-1)*z ∈ I • deep h q := Ideal.mul_mem_mul hq hz
    rw [← hz'] at hu
    simpa only [sub_mul,one_mul,sub_sub_cancel] using sub_mem hu hv
  obtain ⟨r,hr,ht⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (deep h q) (IsNoetherian.noetherian _) he
  have hn : r ≠ 0 := by
    rintro rfl
    rw [zero_sub] at hr
    apply hp
    apply eq_top_iff.mpr
    intro a _
    simpa using I.mul_mem_left a (neg_mem_iff.mp hr)
  exact (mul_eq_zero.mp (ht x hx)).resolve_left hn

end Septic.QuarticMotion
