import Septic.CurveIndexResiduePlace
import Septic.SeriesHensel
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Записка 04. §2, лемма 3. Место по вложению в поле частных формальных рядов. -/
namespace Septic.CurveIndex
open PowerSeries
open scoped Classical
variable {k E F L : Type} [Field k] [Field E] [Field F] [Field L] [Algebra k E] [Algebra k F]
    [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L]
    {j : E →+* L} {s : E ≃ₐ[k] E} {β : F ≃ₐ[k] F}

def seriesPlace (j : E →+* L)
    (hj : ∀ a : k, j (algebraMap k E a) = algebraMap F⟦X⟧ L (C (algebraMap k F a))) :
    ScalarPlace k E F where
  atValue b f := ∃ w : F⟦X⟧, j b = algebraMap F⟦X⟧ L w ∧ constantCoeff w = f
  uniq := by
    rintro _ _ _ ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩
    exact congrArg constantCoeff (IsFractionRing.injective F⟦X⟧ L (hw.symm.trans hv))
  const a := ⟨_,hj a,constantCoeff_C _⟩
  mul := by
    rintro _ _ _ _ ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨w*v,by rw [map_mul,hw,hv,map_mul],map_mul _ _ _⟩
  total b := by
    rcases ValuationRing.isInteger_or_isInteger F⟦X⟧ (j b) with ⟨w,hw⟩|⟨w,hw⟩
    · exact Or.inl ⟨_,w,hw.symm,rfl⟩
    exact Or.inr ⟨_,w,by rw [map_inv₀,hw],rfl⟩
  inv := by
    rintro _ _ ⟨w,hw,rfl⟩ hn
    obtain ⟨v,hv⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    refine ⟨↑v⁻¹,?_,?_⟩
    · rw [map_inv₀,hw,← hv]
      exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul,← Units.val_mul,inv_mul_cancel,
        Units.val_one,map_one])).symm
    rw [← hv]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,← Units.val_mul,inv_mul_cancel,
      Units.val_one,map_one])

end Septic.CurveIndex
