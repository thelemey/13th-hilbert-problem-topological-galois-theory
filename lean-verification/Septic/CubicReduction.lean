import Septic.CubicWeight

/-! Записка 49, §6. В произведении идеалов двух точек заменяем пару
её суммой. Степень нормы уменьшается ровно на число исчезнувших
конечных точек. Остальной множитель I произволен. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Classical
noncomputable section
variable {M : Type} [Field M] {W : WeierstrassCurve M}

def atPoint : W.toAffine.Point → Ideal W.toAffine.CoordinateRing
  | .zero => 1
  | .some (x := x) (y := y) _ => XYIdeal W.toAffine x (C y)

def finiteCount : W.toAffine.Point → ℕ
  | .zero => 0
  | .some _ => 1

theorem pair_reduction (P R : W.toAffine.Point)
    {I : Ideal W.toAffine.CoordinateRing} {f : W.toAffine.CoordinateRing}
    (hf : f ≠ 0) (hm : f ∈ (atPoint P * atPoint R)*I) :
    ∃ g : W.toAffine.CoordinateRing, g ≠ 0 ∧ g ∈ atPoint (P+R)*I ∧
      weight g + finiteCount P + finiteCount R = weight f + finiteCount (P+R) := by
  cases P with
  | zero =>
    rw [← Point.zero_def,zero_add]
    refine ⟨f,hf,?_,rfl⟩
    simpa only [atPoint,one_mul] using hm
  | @some x y h =>
    cases R with
    | zero =>
      rw [← Point.zero_def,add_zero]
      refine ⟨f,hf,?_,rfl⟩
      simpa only [atPoint,mul_one] using hm
    | @some w t k =>
      by_cases he : x = w ∧ y = W.toAffine.negY w t
      · rw [Point.add_of_Y_eq he.1 he.2]
        simp only [atPoint,he.1,he.2,XYIdeal_neg_mul k,XIdeal] at hm
        obtain ⟨g,hg,rfl⟩ := Ideal.mem_span_singleton_mul.mp hm
        have hn := right_ne_zero_of_mul hf
        refine ⟨g,hn,?_,?_⟩
        · change g ∈ (1 : Ideal W.toAffine.CoordinateRing)*I
          rwa [one_mul]
        · rw [weight_mul (XClass_ne_zero _) hn,weight_vertical]
          change weight g + 1 + 1 = 2 + weight g + 0
          omega
      · rw [Point.add_some he]
        let u := W.toAffine.addX x w (W.toAffine.slope x w y t)
        let L := linePolynomial x y (W.toAffine.slope x w y t)
        have ha : XClass W.toAffine u * f ∈ XIdeal W.toAffine u *
            ((atPoint (Point.some h) * atPoint (Point.some k))*I) :=
          Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hm
        rw [← mul_assoc,atPoint,atPoint,XYIdeal_mul_XYIdeal h.1 k.1 he,mul_assoc,YIdeal] at ha
        obtain ⟨g,hg,hg'⟩ := Ideal.mem_span_singleton_mul.mp ha
        have hn := mul_ne_zero (XClass_ne_zero (W' := W.toAffine) u) hf
        have hz : g ≠ 0 := right_ne_zero_of_mul (hg'.symm ▸ hn :
          YClass W.toAffine L * g ≠ 0)
        refine ⟨g,hz,hg,?_⟩
        have hd := congrArg weight hg'
        rw [weight_mul (YClass_ne_zero _) hz,weight_mul (XClass_ne_zero _) hf,
          weight_line,weight_vertical] at hd
        change weight g + 1 + 1 = weight f + 1
        omega

end
end Septic.Cubic
