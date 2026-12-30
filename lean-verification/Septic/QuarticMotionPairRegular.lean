import Septic.QuarticMotionLocalImage

/-! Записка 62. §7. Регулярные дроби по координатам базы с коэффициентами в локальном кольце. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin
variable {k M R I : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {V : ValuationSubring M} {s : I → M} {x : M} {η : R →ₐ[k] M}

def PairRegular (V : ValuationSubring M) (η : R →ₐ[k] M) (s : I → M) (x : M) :=
  ∃ (P Q : MvPolynomial I R) (d : V), IsUnit d ∧
    MvPolynomial.eval₂Hom η.toRingHom s Q = (d : M) ∧
    x = MvPolynomial.eval₂Hom η.toRingHom s P / (d : M)

theorem PairRegular.mix (hx : PairRegular V η s x) (hη : ∀ a, η a ∈ V) :
    RegularMix V (parameterImage η) s x := by
  obtain ⟨P,Q,d,hd,he,hx⟩ := hx
  have hh := local_polynomial hη s Q
  rw [he] at hh
  exact ⟨_,local_polynomial hη s P,_,hh,IsLocalRing.residue V d,⟨d,rfl,rfl⟩,
    (IsLocalRing.residue_ne_zero_iff_isUnit d).mpr hd,hx⟩

theorem no_pair_regular {D : Type} {z : D → M}
    (h : ∀ F : IntermediateField k M, Algebra.trdeg k F ≤ 2 →
      ¬ ∀ l, RegularMix V F s (z l))
    (hη : ∀ a, η a ∈ V) (hd : Algebra.trdeg k R ≤ 2) :
    ¬ ∀ l, PairRegular V η s (z l) :=
  fun hz => h _ ((parameter_image_bound η).trans hd) (fun l => (hz l).mix hη)

end Septic.QuarticMotion
