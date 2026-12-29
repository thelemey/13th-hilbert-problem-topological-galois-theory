import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Module.Basic

/-! Записка 49, §7. Бесконечность объединения ядер [2ⁿ]
следует из сюръективности удвоения и нетривиальности ядра [2]. -/
namespace Septic.Deformation
variable {A : Type*} [AddCommGroup A]

def TwoPrimary (P : A) : Prop := ∃ n : ℕ, (2^n : ℕ) • P = 0

theorem infinite_halves (hh : ∀ P : A, ∃ Q : A, Q + Q = P)
    (ht : ∃ T : A, T ≠ 0 ∧ T + T = 0) : {P : A | TwoPrimary P}.Infinite := by
  let S := {P : A | TwoPrimary P}
  let f (P : A) := P+P
  have hm : Set.MapsTo f S S := by
    rintro P ⟨n,hn⟩
    exact ⟨n,by rw [show f P = P+P from rfl,smul_add,hn,add_zero]⟩
  have hs : Set.SurjOn f S S := by
    rintro P ⟨n,hn⟩
    obtain ⟨Q,hQ⟩ := hh P
    exact ⟨Q,⟨n+1,by rw [pow_succ,mul_smul,two_smul,hQ,hn]⟩,hQ⟩
  intro h
  obtain ⟨T,ht,hT⟩ := ht
  have hi := ((h.surjOn_iff_bijOn_of_mapsTo hm).mp hs).injOn
  have h₀ : (0:A) ∈ S := ⟨0,by simp⟩
  have h₁ : T ∈ S := ⟨1,by rw [pow_one,two_smul,hT]⟩
  exact ht (hi h₁ h₀ (hT.trans (add_zero _).symm))

end Septic.Deformation
