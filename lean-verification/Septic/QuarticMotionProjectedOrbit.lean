import Septic.QuarticMotionMarkedDirections
import Septic.MotionsNormalize

/-! Записка 62. §6. Доминантная проекция после перестановки меток. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}
variable {π : (Label → M) →ₗ[M] (Label → M)} {y : Label → M}

open Motions
variable [CharZero M]

theorem projected_orbit (hp : π 1 = 0) (hr : Module.finrank M (LinearMap.range π) = 3)
    (hd : ∀ (D : Derivation k M M) z, π (D ∘ z) = D ∘ π z)
    (h₀ : y 0 = 0) (h₁ : y 1 = 1) {s : Fin 2 → Label}
    (h : AlgebraicIndependent k (y ∘ s)) :
    ∃ g : Perm Label, Big k (π (y ∘ g)) := by
  obtain ⟨D,E,p,q,t,hu,hv,hw⟩ := marked_directions h₀ h₁ h
  obtain ⟨g,hg⟩ := marked_range hu hv hw hp hr
  refine ⟨g,D,E,?_⟩
  change Free (π (y ∘ g)) (D ∘ π (y ∘ g)) (E ∘ π (y ∘ g))
  rw [← hd,← hd]
  apply Free.shift p q
  rw [← map_smul,← map_smul,← map_sub,← map_sub]
  exact hg

omit [CharZero M] in
theorem unnormalize (hp : π 1 = 0) (hy : y 1 ≠ y 0) {g : Perm Label}
    (h : Big k (π (normed y 0 1 ∘ g))) : Big k (π (y ∘ g)) := by
  have he : y ∘ g = (y 1 - y 0) • (normed y 0 1 ∘ g) + y 0 • (1 : Label → M) := by
    funext l
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,normed,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hy),mul_one,sub_add_cancel]
  rw [he,map_add,map_smul,map_smul,hp,smul_zero,add_zero]
  exact h.scale (sub_ne_zero.mpr hy)

end Septic.QuarticMotion
