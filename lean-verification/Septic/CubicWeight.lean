import Septic.QuarterCurve
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.ComputeDegree

/-! Записка 49, §6. Степень нормы функции на аффинной кубике.
У вертикали она равна двум, у любой невертикальной прямой трём.
Функция степени нуль, отличная от нуля, обратима. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine CoordinateRing
variable {M : Type} [Field M] {W : WeierstrassCurve M}
noncomputable section

def weight (f : W.toAffine.CoordinateRing) := (Algebra.norm M[X] f).natDegree

theorem weight_mul {f g : W.toAffine.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    weight (f*g) = weight f + weight g := by
  have hn := fun {x : W.toAffine.CoordinateRing} => (Algebra.norm_ne_zero_iff_of_basis
    (CoordinateRing.basis W.toAffine) (x := x)).mpr
  rw [weight,map_mul,natDegree_mul (hn hf) (hn hg)]
  rfl

theorem weight_vertical (W : WeierstrassCurve M) (x : M) :
    weight (XClass W.toAffine x) = 2 := by
  have he : XClass W.toAffine x = (X-C x) • (1 : W.toAffine.CoordinateRing) +
      (0 : M[X]) • mk W.toAffine X := by
    rw [zero_smul,add_zero,CoordinateRing.smul,mul_one]
    rfl
  rw [he,weight,norm_smul_basis]
  simp [natDegree_pow]

theorem weight_line (W : WeierstrassCurve M) (x y m : M) :
    weight (YClass W.toAffine (linePolynomial x y m)) = 3 := by
  have he : YClass W.toAffine (linePolynomial x y m) =
      (-linePolynomial x y m) • (1 : W.toAffine.CoordinateRing) +
        (1 : M[X]) • mk W.toAffine X := by
    rw [one_smul,CoordinateRing.smul,mul_one,map_neg,map_neg,YClass,map_sub]
    ring
  rw [he,weight,norm_smul_basis]
  unfold linePolynomial
  compute_degree!

theorem weight_unit {f : W.toAffine.CoordinateRing} (hf : f ≠ 0)
    (hd : weight f = 0) : IsUnit f := by
  have hn := (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W.toAffine)).mpr hf
  have hu : IsUnit (Algebra.norm M[X] f) := by
    have he := eq_C_of_natDegree_eq_zero hd
    rw [he] at hn ⊢
    exact (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hn)).map C
  obtain ⟨p,q,rfl⟩ := exists_smul_basis_eq f
  have hm := hu.map (algebraMap M[X] W.toAffine.CoordinateRing)
  change IsUnit (AdjoinRoot.of W.toAffine.polynomial (Algebra.norm M[X]
    (p • (1 : W.toAffine.CoordinateRing) + q • mk W.toAffine X))) at hm
  rw [coe_norm_smul_basis,map_mul] at hm
  have ha := isUnit_of_mul_isUnit_left hm
  rw [map_add,map_mul] at ha
  rwa [CoordinateRing.smul,CoordinateRing.smul,mul_one]

end
end Septic.Cubic
