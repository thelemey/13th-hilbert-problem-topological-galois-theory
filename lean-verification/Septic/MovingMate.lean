import Septic.MarkedMu
import Septic.ShortMovement

/-! Записка 49, §7. Явное вычисление на постоянной короткой модели.
Непостоянство μ влечёт непостоянство абсцисс Qₓ и 4Qₓ. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve WeierstrassCurve.Affine Twist IntermediateField
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] {P : Quartic M}
    {r q u x y : M} {W : WeierstrassCurve M}

def changeX (C : VariableChange M) (x : M) := (x-C.r)/(C.u:M)^2
def changeY (C : VariableChange M) (x y : M) := (y-C.s*(x-C.r)-C.t)/(C.u:M)^3

set_option maxHeartbeats 600000 in
theorem change_equation (C : VariableChange M) (he : W.toAffine.Equation x y) :
    (C • W).toAffine.Equation (changeX C x) (changeY C x y) := by
  rw [equation_iff] at he ⊢
  simp only [toAffine,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,Units.val_inv_eq_inv_val,changeX,changeY]
  have hu := C.u.ne_zero
  field_simp
  linear_combination he

theorem short_invariant (hu : IsAlgebraic F u) (hx : IsAlgebraic F x) :
    IsAlgebraic F (markedInvariant (short u) x) := by
  let S := algebraicClosure F M
  have ha : u ∈ S := mem_algebraicClosure_iff.mpr hu
  have hb : x ∈ S := mem_algebraicClosure_iff.mpr hx
  rw [markedInvariant,short_c4,show (short u).b₂ = 0 by simp [b₂,short],add_zero]
  exact mem_algebraicClosure_iff.mp (S.div_mem
    (S.mul_mem (by norm_num) (pow_mem (S.mul_mem (by norm_num) hb) 2))
    (S.mul_mem (S.neg_mem (by norm_num)) ha))

variable [CharZero M]

theorem mate_transcendental (h : muDen P r ≠ 0) (hm : Transcendental F (muInvariant P r))
    (hu : IsAlgebraic F u) (C : VariableChange M)
    (hc : C • pointed (shiftQ P r) = short u) :
    Transcendental F (changeX C (mateX (shiftQ P r))) := by
  intro hx
  apply hm
  rw [mu_shift P r h,← marked_change _ C,hc]
  exact short_invariant hu hx

theorem mate_four (h : muDen P r ≠ 0) (hm : Transcendental F (muInvariant P r))
    (hq : q^2 = shiftQ P r 0) (hn : q ≠ 0) (hu : IsAlgebraic F u)
    (C : VariableChange M) (hc : C • pointed (shiftQ P r) = short u) [(short u).IsElliptic] :
    let Q := shiftQ P r
    let a := changeX C (mateX Q)
    let b := changeY C (mateX Q) (mateY Q q)
    ∃ (ho : (short u).toAffine.Nonsingular a b), Transcendental F a ∧
      ∃ (X Y : M) (h' : (short u).toAffine.Nonsingular X Y),
        Transcendental F X ∧ (4 : ℕ) • Point.some ho = Point.some h' := by
  intro Q a b
  have ho : (short u).toAffine.Nonsingular a b := by
    rw [← equation_iff_nonsingular,← hc]
    exact change_equation C (mate_point hq hn)
  have ht := mate_transcendental h hm hu C hc
  obtain ⟨_,_,hd,ht',he⟩ := short_double hu ht ho
  obtain ⟨X,Y,hh,hX,he'⟩ := short_double hu ht' hd
  refine ⟨ho,ht,X,Y,hh,hX,?_⟩
  rw [show (4:ℕ) = 2+2 by decide,add_smul,two_smul,he,he']

end Septic.Diagram.Pointed
