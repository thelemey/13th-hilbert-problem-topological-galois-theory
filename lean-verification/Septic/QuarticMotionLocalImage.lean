import Septic.QuarticMotionRegularMix
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! Записка 62. §7. Поле значений локального кольца точки параметров. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin
variable {k M R I : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {V : ValuationSubring M} {s : I → M} {x : M} {η : R →ₐ[k] M}

noncomputable abbrev parameterImage (η : R →ₐ[k] M) :=
  adjoin k (Set.range η)

theorem parameter_image_bound (η : R →ₐ[k] M) :
    Algebra.trdeg k (parameterImage η) ≤ Algebra.trdeg k R := by
  let B := Algebra.adjoin k (Set.range η)
  have he : B = η.range := by
    refine le_antisymm (Algebra.adjoin_le (fun _ hx => hx)) ?_
    exact fun _ hx => Algebra.subset_adjoin hx
  have hh := trdeg_add_eq k B (A:=parameterImage η)
  rw [trdeg_eq_zero (R:=B),add_zero] at hh
  rw [← hh,he]
  exact trdeg_le_of_surjective η.rangeRestrict η.rangeRestrict_surjective

theorem local_polynomial (hη : ∀ a, η a ∈ V) (s : I → M) (P : MvPolynomial I R) :
    MvPolynomial.eval₂Hom η.toRingHom s P ∈ chartRing V (parameterImage η) s := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact Subring.subset_closure (Or.inr ⟨subset_adjoin k _ (Set.mem_range_self a),hη a⟩)
  | add p q hp hq => rw [map_add];exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.eval₂Hom_X']
    exact mul_mem hp (Subring.subset_closure (Or.inl (Set.mem_range_self i)))

end Septic.QuarticMotion
