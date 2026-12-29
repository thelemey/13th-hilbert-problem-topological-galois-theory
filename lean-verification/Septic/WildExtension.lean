import Septic.WildGalois
import Septic.FrobeniusSeparating
import Septic.TraceExtension

/-! Записка 56. §2. Нормализация продолжения дискретного места в характеристике 17. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L]
    (h : CurveField k K) (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

open Polynomial IntermediateField
open scoped IntermediateField

omit [CharP K 17] [IsGalois K L] [FiniteDimensional K L] in
theorem normalize {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation L Γ} {x : L} (H : CurveField k L)
    (hc : ∀ a : k, w (algebraMap k L a) ≤ 1) (hs : x ∉ pBase k L) (hw : w x < 1) :
    ∃ v, CurvePlace k v ∧ OverValuation v w ∧ v x < 1 := by
  have hx := outside hs
  letI := separating H hs
  letI := finite_parameter H.fg H.trdeg hx
  obtain ⟨_,_,_,_,he⟩ := parameter_fraction hx
  let R := integralClosure k[X] L
  letI : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension k⟮x⟯ L
  letI : IsDedekindDomain R := integralClosure.isDedekindDomain k[X] k⟮x⟯ L
  have hr (a : R) : w (algebraMap R L a) ≤ 1 :=
    over_integral (A:=k[X]) (fun p => by rw [he];exact over_polynomial hc hw.le p) a.property
  have ht : algebraMap R L (algebraMap k[X] R X) = x := by
    rw [← IsScalarTower.algebraMap_apply,he,aeval_X]
  have hn : algebraMap k[X] R X ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ht
    exact hx (ht ▸ isAlgebraic_zero)
  obtain ⟨P,_,hp⟩ := over_valuation_center hr hn (by rw [ht];exact hw)
  exact ⟨_,⟨P.valuation_surjective L,fun a => hp.reflect (hc a)⟩,hp,hp.reflect_lt hw⟩

include H in
theorem extend_place {v : Valuation K ℤᵐ⁰} (hv : CurvePlace k v) :
    ∃ w : Valuation L ℤᵐ⁰, CurvePlace k w ∧ AbovePlace v w := by
  obtain ⟨V,hV⟩ := extend_curve_place v (algebraMap K L)
  have hc (a : k) : V.valuation (algebraMap k L a) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply k K L]
    exact hV.integral _ (hv.2 a)
  have ht := separating_up (L:=L) (uniformizer_outside k hv.parameter)
  obtain ⟨w,hw,ho,_⟩ := normalize H hc ht (hV.small _ hv.parameter.small)
  exact ⟨w,hw,fun x hx => ho.reflect (hV.integral x hx),fun x hx => ho.reflect_lt (hV.small x hx)⟩

end Septic.Wild
