import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Записка 04. §§3, 4. Теорема Гильберта 90 в форме, нужной для рациональных сечений. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {c : G → D}

theorem artin_sum [Fintype G] (hi : Function.Injective τ) (hn : c 1 ≠ 0) :
    ∃ a : D, ∑ g, c g * τ g a ≠ 0 := by
  by_contra! hh
  have hl : LinearIndependent D (fun g : G => (τ g : D → D)) :=
    (linearIndependent_monoidHom D D).comp
      (fun g => (τ g).toAlgHom.toRingHom.toMonoidHom)
      (fun _ _ he => hi (AlgEquiv.ext fun a => DFunLike.congr_fun he a))
  have he : ∑ g, c g • (τ g : D → D) = 0 := by
    funext a
    rw [sum_apply]
    exact hh a
  exact hn (Fintype.linearIndependent_iff.mp hl c he 1)

theorem rational_trivialization [Finite G] (hi : Function.Injective τ) (hn : c 1 ≠ 0)
    (hc : ∀ g h, c (g*h) = c g * τ g (c h)) :
    ∃ a : D, a ≠ 0 ∧ ∀ g, τ g a * c g = a := by
  letI := Fintype.ofFinite G
  obtain ⟨x,hx⟩ := artin_sum hi hn
  refine ⟨_,hx,fun g => ?_⟩
  rw [mul_comm,map_sum,mul_sum]
  have he (r : G) : c g * τ g (c r * τ r x) = c (g*r) * τ (g*r) x := by
    rw [map_mul,hc,← mul_assoc,map_mul]
    rfl
  simp only [he]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun r => c r * τ r x)

end Septic.CurveIndex
