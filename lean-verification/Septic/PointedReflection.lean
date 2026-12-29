import Septic.PointedChord
import Septic.QuarterCurve

/-! Записка 49, §6. Инволюция первого двойного накрытия в законе
группы. При совпадении двух листов проверяем формулу для касательной. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine
open scoped Classical
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q x v u z w t : M}

theorem Graph.tangent_nonvertical (g : Graph Q q x 0 u z)
    (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : (0:M)^2 = quarticAt Q x)
    (hs : (pointed Q).toAffine.Nonsingular u z) : z ≠ (pointed Q).toAffine.negY u z := by
  intro he
  have hz : 2*z = 0 := by
    simp only [negY,toAffine,pointed] at he
    linear_combination he
  have hd := g.chord_tangent hq hn hx hv
  rw [hz,mul_zero] at hd
  rcases ((nonsingular_iff _ _).mp hs).2 with h | h
  · exact h (by simpa only [pointed,toAffine,zero_mul] using hd)
  · exact h he

theorem Graph.slope (g : Graph Q q x v u z) (g' : Graph Q q x (-v) w t)
    (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x)
    (hs : (pointed Q).toAffine.Nonsingular u z) :
    ¬(u = w ∧ z = (pointed Q).toAffine.negY w t) ∧
    (pointed Q).toAffine.slope u w z t = chord Q q x := by
  by_cases hu : u = w
  · subst w
    have hz : z = t := mul_left_cancel₀ (mul_ne_zero (show (2:M) ≠ 0 by norm_num) hn)
      (g.snd.symm.trans g'.snd)
    subst t
    have h0 : v = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (show (4:M) ≠ 0 by norm_num) hn)
      linear_combination g'.fst - g.fst
    subst v
    have hy := g.tangent_nonvertical hq hn hx hv hs
    refine ⟨fun h => hy h.2,?_⟩
    rw [slope_of_Y_ne rfl hy,div_eq_iff (sub_ne_zero.mpr hy)]
    have he := g.chord_tangent hq hn hx hv
    simp only [negY,toAffine,pointed] at he ⊢
    linear_combination -he
  · refine ⟨fun h => hu h.1,?_⟩
    rw [slope_of_X_ne hu,div_eq_iff (sub_ne_zero.mpr hu)]
    linear_combination g.chord_line hq hn hx hv -
      g'.chord_line hq hn hx (by rwa [neg_sq])

theorem Graph.reflection (g : Graph Q q x v u z) (g' : Graph Q q x (-v) w t)
    (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x)
    (hs : (pointed Q).toAffine.Nonsingular u z)
    (hs' : (pointed Q).toAffine.Nonsingular w t)
    (hm : (pointed Q).toAffine.Nonsingular (mateX Q) (mateY Q q)) :
    Point.some hs + Point.some hs' = Point.some hm := by
  obtain ⟨hnv,hl⟩ := g.slope g' hq hn hx hv hs
  rw [Point.add_some hnv,Point.some.injEq,hl]
  have ha : (pointed Q).toAffine.addX u w (chord Q q x) = mateX Q := by
    simpa [addX,pointed,toAffine] using g.chord_sum g' hq hn hx
  refine ⟨ha,?_⟩
  rw [addY,negAddY,ha,g.chord_line hq hn hx hv]
  simp [negY,pointed,toAffine]

end Septic.Diagram.Pointed
