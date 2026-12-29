import Septic.MovingMultiples
import Septic.ShortMovement
import Mathlib.Tactic.ComputeDegree

/-! Записка 49, §6. Непостоянство всех ненулевых кратных точки
на короткой модели. Конечность изогений не требуется. -/
namespace Septic.Twist
open Polynomial WeierstrassCurve Affine Quarter IntermediateField Cubic
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M] {u : M}

theorem order_two (u : M) [(short u).IsElliptic] :
    ∃ C : (short u).toAffine.Point, C ≠ 0 ∧ C+C = 0 := by
  let f := X^3+C (3*u)*X+C (2*u)
  have he : f.natDegree = 3 := by unfold f; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f (by
    intro h; rw [natDegree_eq_of_degree_eq_some h] at he; contradiction)
  have hz : x^3+3*u*x+2*u = 0 := by simpa [f,IsRoot] using hx
  have hp : (short u).toAffine.Nonsingular x 0 := by
    rw [← equation_iff_nonsingular,equation_iff]
    simp [short,toAffine,hz]
  refine ⟨Point.some hp,Point.some_ne_zero hp,?_⟩
  apply Point.add_self_of_Y_eq
  simp [short,toAffine,negY]

variable [CharZero M]

omit [IsAlgClosed M] in
theorem double_moves (hu : IsAlgebraic F u) (P : (short u).toAffine.Point)
    (hp : Moves F P) : Moves F (P+P) := by
  obtain ⟨x,hx,ht⟩ := hp
  cases P with
  | zero => contradiction
  | @some a b ha =>
    obtain rfl : a = x := Option.some.inj hx
    obtain ⟨w,_,_,hw,he⟩ := short_double hu ht ha
    exact ⟨w,by rw [he]; rfl,hw⟩

theorem multiples_over (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {V : WeierstrassCurve F} (hV : V.baseChange M = short u)
    [(short u).IsElliptic] (hu : IsAlgebraic F u)
    {P : (short u).toAffine.Point} (hp : Moves F P) {n : ℤ} (hn : n ≠ 0) :
    Moves F (n • P) := by
  obtain ⟨C,hC,h2⟩ := order_two u
  have hh (A : WeierstrassCurve M) {B : WeierstrassCurve F} (he : B.baseChange M = A)
      (hdbl : ∀ R : A.toAffine.Point, Moves F R → Moves F (R+R))
      (C P : A.toAffine.Point) (hc : C ≠ 0) (h2 : C+C = 0) (hp : Moves F P) :
      Moves F (n • P) := by
    subst A
    exact moves_integer hd hf hdbl hc h2 hp hn
  exact hh _ hV (double_moves hu) C P hC h2 hp

end Septic.Twist
