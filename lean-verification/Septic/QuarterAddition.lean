import Septic.QuarterCurve

/-! Записка 49, §3. Сдвиг на H в модели Вейерштрасса.
Координата X равна b(1+Y)/(1-Y), а Z=bX/T. На другой проекции
после того же дробно-линейного преобразования получается b(1+T)/(1-T). -/
namespace Septic.Quarter
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {b Y T X Z : F}

def coord (b Y : F) : F := b*(1+Y)/(1-Y)

def ordinate (b Y T : F) : F := b * coord b Y / T

theorem coord_eq (hy : Y ≠ 1) : X = coord b Y ↔ X-b = (X+b)*Y := by
  have hn := sub_ne_zero.mpr (Ne.symm hy)
  rw [coord,eq_div_iff hn]
  constructor <;> intro h <;> linear_combination h

theorem lift_point [(curve b).IsElliptic] (hy : Y ≠ 1) (ht : T ≠ 0)
    (h : b * (1-Y^2) * (1-T^2) = 4*Y^2*T^2) :
    (curve b).toAffine.Nonsingular (coord b Y) (ordinate b Y T) := by
  rw [← equation_iff_nonsingular,affine_iff]
  have hn := sub_ne_zero.mpr (Ne.symm hy)
  unfold ordinate coord
  field_simp
  linear_combination b^3*(1+Y)*h

theorem slope_identity (hx : X ≠ b) (h : Z^2 - b^2 * X^2 = X*(X-b)^2) :
    let U := (curve b).toAffine.addX X b ((Z- -(b^2))/(X-b))
    (U-b)*Z = b*X*(U+b) := by
  have hn := sub_ne_zero.mpr hx
  simp only [addX,curve,toAffine]
  field_simp
  linear_combination (-X*b+Z+2*b^2)*h

variable [CharZero F]

theorem coord_ne (hb : b ≠ 0) (hy : Y ≠ 1) (hz : Y ≠ 0) : coord b Y ≠ b := by
  intro he
  have h := (coord_eq hy).mp he.symm
  apply mul_ne_zero (mul_ne_zero (show (2 : F) ≠ 0 by norm_num) hb) hz
  linear_combination -h

theorem translate_x (hb : b ≠ 0) (h1 : Y ≠ 1) (h0 : Y ≠ 0)
    (hm : Y ≠ -1) (ht : T ≠ 0) (ht' : T ≠ 1)
    (h : (curve b).toAffine.Nonsingular (coord b Y) (ordinate b Y T)) :
    (curve b).toAffine.addX (coord b Y) b
      ((curve b).toAffine.slope (coord b Y) b (ordinate b Y T) (-(b^2))) = coord b T := by
  have hx := coord_ne hb h1 h0
  have hn : 1+Y ≠ 0 := by
    rw [add_comm]
    exact sub_neg_eq_add Y 1 ▸ sub_ne_zero.mpr hm
  have hu : coord b Y ≠ 0 := div_ne_zero (mul_ne_zero hb hn) (sub_ne_zero.mpr (Ne.symm h1))
  have hz : ordinate b Y T ≠ 0 := div_ne_zero (mul_ne_zero hb hu) ht
  have he : b*coord b Y = ordinate b Y T * T := (div_mul_cancel₀ _ ht).symm
  rw [slope_of_X_ne hx,coord_eq ht']
  apply mul_right_cancel₀ hz
  have idn := slope_identity hx ((affine_iff ..).mp h.1)
  rw [idn,he]
  ring

theorem translate (hb : b ≠ 0) [(curve b).IsElliptic]
    (h1 : Y ≠ 1) (h0 : Y ≠ 0) (hm : Y ≠ -1) (ht : T ≠ 0) (ht' : T ≠ 1)
    (h : (curve b).toAffine.Nonsingular (coord b Y) (ordinate b Y T)) :
    ∃ (z : F) (e : (curve b).toAffine.Nonsingular (coord b T) z),
      Point.some h + point b = Point.some e := by
  unfold point
  rw [Point.add_of_X_ne (coord_ne hb h1 h0)]
  generalize he : coord b T = U
  rw [← translate_x hb h1 h0 hm ht ht' h] at he
  subst U
  exact ⟨_,_,rfl⟩

end
end Septic.Quarter
