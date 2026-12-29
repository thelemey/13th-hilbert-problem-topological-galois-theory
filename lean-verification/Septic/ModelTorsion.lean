import Septic.TorsionCentralizer
import Septic.FourTorsionPoints
import Septic.MovingRelations

/-! Записка 49, §7. Ненулевые кратные на модели и выбор знака
полулинейного переноса по точкам 2-примарного кручения. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {P : Points (model p) M}

theorem model_multiple (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) (hP : Moves F P) {n : ℕ} (hn : n ≠ 0) :
    Moves F (n • P) := by
  letI := model_elliptic hp hp'
  have hu : IsAlgebraic F (algebraMap F M p/(1728-algebraMap F M p)) :=
    by simpa only [map_div₀,map_sub,map_ofNat] using
      (isAlgebraic_algebraMap (A := M) (p/(1728-p)))
  have hh (A : WeierstrassCurve M) [A.IsElliptic] (u : M) (he : A = short u)
      {B : WeierstrassCurve F} (hB : B.baseChange M = A) (hu : IsAlgebraic F u)
      {P : A.toAffine.Point} (ht : Moves F P) : Moves F (n • P) := by
    subst A
    obtain ⟨C,hC,h2⟩ := order_two u
    have h (A : WeierstrassCurve M) (he : B.baseChange M = A)
        (hdbl : ∀ R : A.toAffine.Point, Moves F R → Moves F (R+R))
        (C P : A.toAffine.Point) (hc : C ≠ 0) (h2 : C+C = 0) (ht : Moves F P) :
        Moves F (n • P) := by
      subst A
      exact moves_multiple hd hf hdbl hc h2 ht hn
    exact h _ hB (double_moves hu) C P hC h2 ht
  exact hh _ _ (base_model (M := M) p) rfl hu hP

theorem TwoPrimary.constant (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) (h : TwoPrimary P) : ¬ Moves F P := by
  obtain ⟨n,hn⟩ := h
  intro hm
  have hh := model_multiple hd hf hp hp' hm (show (2 : ℕ)^n ≠ 0 from by positivity)
  rw [hn] at hh
  exact not_moves_zero _ _ hh

theorem torsion_asymmetric (hp : p ≠ 0) (hp' : p ≠ 1728) :
    ∃ T : Points (model p) M, TwoPrimary T ∧ T ≠ -T := by
  let A := (model p).baseChange M
  have ht := two_count (W := A) (by simp [A,WeierstrassCurve.map,model,short])
    (by simp [A,WeierstrassCurve.map,model,short])
  by_contra! h
  have he : {T : A.toAffine.Point | T+T = 0}.Finite := ht.1
  apply infinite_torsion (M := M) hp hp'
  apply he.subset
  intro T hT
  exact add_eq_zero_iff_eq_neg.mpr (h T hT)

end Septic.Deformation
