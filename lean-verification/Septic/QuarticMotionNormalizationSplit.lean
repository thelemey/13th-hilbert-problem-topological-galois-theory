import Septic.QuarticMotionNormalizationChart
import Septic.QuarticMotionKummerChart

/-! Записка 62. §9. Степенное расщепление с точным порядком в исходной гладкой точке. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {M : Type} [Field M] [Algebra ℂ M] {A : Subalgebra ℂ M} {L : IntermediateField ℂ M}
    {e : A →ₐ[ℂ] ℂ}

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 1200000 in
theorem NormalizationChart.kummer [FiniteDimensional L M] [IsNoetherianRing A]
    (H : NormalizationChart L e) (ha : ∀ a : A, (a : M) ∈ L)
    (hf : ∀ x : L, ∃ a b : A, (x : M) = (a : M) / (b : M)) :
    KummerChart L e := by
  letI : Algebra A L := (toMarked ha).toAlgebra
  haveI : IsFractionRing A L := (marked_fractions ha hf).1
  haveI : IsScalarTower A L M := (marked_fractions ha hf).2
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  haveI : Algebra.IsSeparable L M := inferInstance
  haveI : IsScalarTower A (integralClosure A M) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsFractionRing (integralClosure A M) M :=
    integralClosure.isFractionRing_of_finite_extension L M
  letI : TopologicalSpace H.Y := H.topology
  obtain ⟨a,ha'⟩ := log_nonempty
  let z := expThree ⟨a,ha'⟩
  obtain ⟨ι,hι⟩ := (H.first z).embedding L
  have hi (x : integralClosure A M) : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  obtain ⟨m,hm,hs⟩ := Above.splits (M:=M) (L:=L) (R:=A) (S:=integralClosure A M)
    H.above hi H.regular H.separates H.cover H.finite H.degree z ι hι
  refine ⟨ι,m,hm,⟨?_,?_⟩,hs⟩
  · intro c
    have hc : algebraMap ℂ L c = algebraMap A L (algebraMap ℂ A c) := rfl
    rw [hc,hι,AlgHom.commutes,MvPowerSeries.c_eq_algebraMap]
  intro f h n hn
  exact ⟨_,hι f,(H.first z).exact hn.1 hn.2⟩

theorem NormalizationChart.affine {s : Set M} (hs : s.Finite) (hL : L = adjoin ℂ s)
    [FiniteDimensional L M] {e : Algebra.adjoin ℂ s →ₐ[ℂ] ℂ}
    (H : NormalizationChart L e) : KummerChart L e := by
  letI : IsNoetherianRing (Algebra.adjoin ℂ s) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨s,hs,rfl⟩)
  exact H.kummer (affine_fractions hL).1 (affine_fractions hL).2

end Septic.QuarticMotion
