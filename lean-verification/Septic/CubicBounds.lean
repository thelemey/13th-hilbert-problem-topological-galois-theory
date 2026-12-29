import Septic.CubicWeight

/-! Записка 49, §6. Оценки степени нормы в координатном кольце.
Веса координат X и Y равны двум и трём. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine CoordinateRing
variable {M : Type} [Field M] {W : WeierstrassCurve M}
noncomputable section

def coordX (W : WeierstrassCurve M) := mk W.toAffine (C X)
def coordY (W : WeierstrassCurve M) := mk W.toAffine X
abbrev scalar (W : WeierstrassCurve M) := algebraMap M W.toAffine.CoordinateRing

theorem scalar_eq (W : WeierstrassCurve M) (a : M) :
    scalar W a = mk W.toAffine (C (C a)) := rfl

theorem weight_X (W : WeierstrassCurve M) : weight (coordX W) = 2 := by
  simpa [coordX,XClass] using weight_vertical W 0

theorem weight_Y (W : WeierstrassCurve M) : weight (coordY W) = 3 := by
  simpa [coordY,YClass,linePolynomial] using weight_line W 0 0 0

theorem weight_scalar (W : WeierstrassCurve M) (a : M) : weight (scalar W a) = 0 := by
  have he : scalar W a = (C a) • (1 : W.toAffine.CoordinateRing) +
      (0 : M[X]) • mk W.toAffine X := by
    rw [zero_smul,add_zero,CoordinateRing.smul,mul_one]
    rfl
  rw [he,weight,norm_smul_basis]
  simp [natDegree_pow]

variable {f g : W.toAffine.CoordinateRing} {m n : ℕ}

theorem weight_product (hf : weight f ≤ m) (hg : weight g ≤ n) : weight (f*g) ≤ m+n := by
  rw [weight,map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hf hg)

theorem weight_power (hf : weight f ≤ m) (n : ℕ) : weight (f^n) ≤ m*n := by
  rw [weight,map_pow,natDegree_pow,mul_comm m]
  exact Nat.mul_le_mul_left n hf

theorem weight_scale (a : M) (hf : weight f ≤ m) : weight (scalar W a*f) ≤ m := by
  simpa using weight_product (weight_scalar W a).le hf

theorem weight_add (hf : weight f ≤ m) (hg : weight g ≤ n) :
    weight (f+g) ≤ max m n := by
  obtain ⟨p,q,rfl⟩ := exists_smul_basis_eq f
  obtain ⟨r,s,rfl⟩ := exists_smul_basis_eq g
  rw [add_add_add_comm,← add_smul,← add_smul]
  simp only [weight,natDegree_le_iff_degree_le,degree_norm_smul_basis,max_le_iff] at hf hg ⊢
  constructor
  · rcases le_total p.degree r.degree with h | h
    · exact (nsmul_le_nsmul_right ((degree_add_le _ _).trans (max_le h le_rfl)) 2).trans
        (hg.1.trans (Nat.cast_le.mpr (le_max_right _ _)))
    · exact (nsmul_le_nsmul_right ((degree_add_le _ _).trans (max_le le_rfl h)) 2).trans
        (hf.1.trans (Nat.cast_le.mpr (le_max_left _ _)))
  · rcases le_total q.degree s.degree with h | h
    · exact (add_le_add_right (nsmul_le_nsmul_right
        ((degree_add_le _ _).trans (max_le h le_rfl)) 2) _).trans
        (hg.2.trans (Nat.cast_le.mpr (le_max_right _ _)))
    · exact (add_le_add_right (nsmul_le_nsmul_right
        ((degree_add_le _ _).trans (max_le le_rfl h)) 2) _).trans
        (hf.2.trans (Nat.cast_le.mpr (le_max_left _ _)))

theorem weight_sub (hf : weight f ≤ m) (hg : weight g ≤ n) :
    weight (f-g) ≤ max m n := by
  simpa [sub_eq_add_neg,scalar] using weight_add hf (weight_scale (-1 : M) hg)

end
end Septic.Cubic
