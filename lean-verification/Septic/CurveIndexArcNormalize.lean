import Septic.CurveIndexArcTailMoments
import Septic.CurveIndexArcSeventh
import Septic.CurveIndexResidueSubstitute

/-! Записка 04. §2, лемма 3. Нормировка произведения семи рядов и сохранение симметрий. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}

noncomputable def arcScale (d : F⟦X⟧) (y : Fin 7 → F⟦X⟧) := fun i => d⁻¹ * y i

theorem arcScale_eq (hd : constantCoeff d ≠ 0) (i : Fin 7) :
    d * arcScale d y i = y i := by
  rw [arcScale,← mul_assoc,PowerSeries.mul_inv_cancel _ hd,one_mul]

theorem arcScale_prod (hd : constantCoeff d ≠ 0) (he : d^7 = -(∏ i, y i)) :
    ∏ i, arcScale d y i = -1 := by
  have hh : ∏ i, y i = -(d^7) := by rw [he,neg_neg]
  simp only [arcScale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hh]
  rw [mul_neg,← mul_pow,PowerSeries.inv_mul_cancel _ hd,one_pow]

theorem arcScale_moments (h : arcMoments y) : arcMoments (arcScale d y) := by
  intro n hn hm
  simp only [arcScale,mul_pow,← mul_sum,h n hn hm,mul_zero]

theorem arcScale_permute [CharZero F] (hd : constantCoeff d ≠ 0)
    (he : d^7 = -(∏ i, y i)) (hb : β (constantCoeff d) = constantCoeff d)
    (hg : ∀ i, actSeries t β (y i) = y (γ i)) (i : Fin 7) :
    actSeries t β (arcScale d y i) = arcScale d y (γ i) := by
  have hh : (actSeries t β d)^7 = d^7 := by
    rw [← map_pow,he,map_neg,map_prod]
    exact congrArg Neg.neg ((prod_congr rfl fun j _ => hg j).trans (Equiv.prod_comp γ y))
  have hu := seventh_unique hh ((actSeries_residue t β d).trans hb) hd
  apply mul_left_cancel₀ (show d ≠ 0 from fun e => hd (by rw [e,map_zero]))
  rw [arcScale_eq hd]
  nth_rw 1 [← hu]
  rw [← map_mul,arcScale_eq hd,hg]

end Septic.CurveIndex
