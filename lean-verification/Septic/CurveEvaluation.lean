import Septic.PolynomialParameter
import Septic.PairFiber

/-! Записка 49, §6. Два вложения кольца функций кривой в поле
трансцендентной степени один. Продолжаем одно до вложения всего поля
в себя, согласованного со вторым на каждой функции. -/
namespace Septic.Curve
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M N A : Type} [Field F] [Field M] [Field N] [Algebra F M] [Algebra F N]
    [CommRing A] [IsDomain A] [Algebra F[X] A] [Algebra.IsAlgebraic F[X] A]
    {x : M} {w : N}

theorem generic_injective (hx : Transcendental F x) (f : A →+* M)
    (hf : ∀ p : F[X], f (algebraMap F[X] A p) = aeval x p) : Function.Injective f := by
  letI : Algebra A M := f.toAlgebra
  letI : Algebra F[X] M := (aeval x : F[X] →ₐ[F] M).toRingHom.toAlgebra
  letI : IsScalarTower F[X] A M := IsScalarTower.of_algebraMap_eq fun p => (hf p).symm
  exact Algebra.IsAlgebraic.injective_tower_top A
    (show Function.Injective (algebraMap F[X] M) from transcendental_iff_injective.mp hx)

theorem transport [IsAlgClosed N] (hd : Algebra.trdeg F M = 1)
    (hx : Transcendental F x) (hw : Transcendental F w)
    (f : A →+* M) (g : A →+* N)
    (hf : ∀ p : F[X], f (algebraMap F[X] A p) = aeval x p)
    (hg : ∀ p : F[X], g (algebraMap F[X] A p) = aeval w p) :
    ∃ σ : M →ₐ[F] N, ∀ a, σ (f a) = g a := by
  have hi := generic_injective hx f hf
  have hj := generic_injective hw g hg
  letI : Algebra.IsAlgebraic F⟮x⟯ M := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg F F⟮x⟯)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,hd,trdeg_singleton hx] at hh
    norm_num at hh
  obtain ⟨_,_,hfrac,ht,he⟩ := parameter_fraction hx
  letI : Algebra.IsAlgebraic F[X] M :=
    ⟨fun y => (IsFractionRing.isAlgebraic_iff F[X] F⟮x⟯ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic y)⟩
  letI : Algebra A M := f.toAlgebra
  letI : Algebra A N := g.toAlgebra
  letI : IsScalarTower F[X] A M :=
    IsScalarTower.of_algebraMap_eq fun p => (he p).trans (hf p).symm
  have hin : Function.Injective (algebraMap F[X] A) := by
    intro p q hp
    exact transcendental_iff_injective.mp hx ((hf p).symm.trans ((congrArg f hp).trans (hf q)))
  letI : Algebra.IsAlgebraic A M := Algebra.IsAlgebraic.extendScalars hin
  letI : NoZeroSMulDivisors A M := by
    constructor
    intro a y h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun ha => hi (ha.trans (map_zero f).symm)) id
  letI : NoZeroSMulDivisors A N := by
    constructor
    intro a y h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun ha => hj (ha.trans (map_zero g).symm)) id
  let σ : M →ₐ[A] N := IsAlgClosed.lift
  have hs (a) : σ (f a) = g a := σ.commutes a
  refine ⟨⟨σ.toRingHom,?_⟩,hs⟩
  intro c
  have hc := hs (algebraMap F[X] A (C c))
  rwa [hf,hg,aeval_C,aeval_C] at hc

end Septic.Curve
