import Septic.HasseValuationFactor
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Записка 55. §6. Продолжение выбранного места констант на произвольное поле с алгебраически независимыми аргументами и независимыми вычетами. -/
namespace Septic.HasseWitt
open IsLocalRing MvPolynomial
variable {K M ι : Type} [Field K] [Field M] [Algebra K M]
    {W : ValuationSubring K} {V : ValuationSubring M}
    {x : ι → M} {j : Resid W →+* Resid V}

def ExtendsPlace (W : ValuationSubring K) (V : ValuationSubring M)
    (j : Resid W →+* Resid V) : Prop :=
  ∀ c : W, Reduces V (algebraMap K M c.val) (j (residue W c))

theorem gauss_place (W : ValuationSubring K) (hx : AlgebraicIndependent K x) :
    ∃ (V : ValuationSubring M) (j : Resid W →+* Resid V) (y : ι → Resid V),
      ExtendsPlace W V j ∧ (∀ i, Reduces V (x i) (y i)) ∧
        letI := j.toAlgebra
        AlgebraicIndependent (Resid W) y := by
  let g := (aeval x : MvPolynomial ι K →ₐ[K] M).toRingHom.comp
    (MvPolynomial.map (σ:=ι) W.subtype)
  have hg : Function.Injective g := fun _ _ he =>
    MvPolynomial.map_injective (f:=W.subtype) (show Function.Injective W.subtype from
      Subtype.val_injective) (hx he)
  let e := MvPolynomial.map (σ:=ι) (residue W)
  have he : Function.Surjective e := MvPolynomial.map_surjective _ residue_surjective
  obtain ⟨V,r,hr,hv⟩ := factor_place g hg e he
  let j := r.comp C
  let y (i : ι) := r (X i)
  refine ⟨V,j,y,fun c => ?_,fun i => ?_,?_⟩
  · have hh := hv (C c)
    change Reduces V (aeval x (MvPolynomial.map W.subtype (C c : MvPolynomial ι W)))
      (r (MvPolynomial.map (residue W) (C c))) at hh
    rw [MvPolynomial.map_C,aeval_C,MvPolynomial.map_C] at hh
    exact hh
  · have hh := hv (X i)
    change Reduces V (aeval x (MvPolynomial.map W.subtype (X i))) (r (MvPolynomial.map (residue W) (X i))) at hh
    rw [MvPolynomial.map_X,aeval_X,MvPolynomial.map_X] at hh
    exact hh
  letI := j.toAlgebra
  have ha : (aeval y : MvPolynomial ι (Resid W) →ₐ[Resid W] Resid V).toRingHom = r := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact aeval_C y c
    · exact aeval_X y i
  rw [algebraicIndependent_iff_injective_aeval]
  change Function.Injective (aeval y : MvPolynomial ι (Resid W) →ₐ[Resid W] Resid V).toRingHom
  rwa [ha]

end Septic.HasseWitt
