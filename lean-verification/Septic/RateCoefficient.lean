import Septic.RateIndependent
import Septic.GenusForms

/-! Записка 50. Преобразование производной автоморфизмом и одномерность регулярных форм в роде один. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
variable {A B : F}
open InvariantForm

variable [CharZero M] {d : Derivation F M M}

theorem derivative_multiple [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0) (e : M ≃ₐ[F] M) :
    ∃ c : M, ∀ x, d (e x) = c*e (d x) := by
  let D := pullDerivative e d
  obtain ⟨x,hx,hn⟩ := moving_transcendental hd
  let u := D x/d x
  have he : D = u • d := by
    apply sub_eq_zero.mp
    by_contra ht
    exact rate_nonzero h.trdeg ht hx (by
      rw [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm)
  refine ⟨e u,fun y => ?_⟩
  have hu : e.symm (d (e y)) = u*d y := by
    change D y = u*d y
    rw [he,Derivation.smul_apply,smul_eq_mul]
  exact (e.symm_apply_eq.mp hu).trans (map_mul e _ _)

theorem form_multiple [IsAlgClosed F] (h : CurveField F M) (hg : gapGenus F M = 1)
    (hd : d ≠ 0) (hx : RegularForm d x) (hn : x ≠ 0) (hy : RegularForm d y) :
    ∃ a : F, y = algebraMap F M a*x := by
  let z : regularSpace d := ⟨x,hx⟩
  have hz : z ≠ 0 := fun he => hn (congrArg Subtype.val he)
  obtain ⟨_,he⟩ := h.regular_dimension hd
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp (he.trans hg)
    (⟨y,hy⟩ : regularSpace d)
  have hb : a • x = y := congrArg Subtype.val ha
  exact ⟨a,hb.symm.trans (Algebra.smul_def a x)⟩

end Septic.Descent
