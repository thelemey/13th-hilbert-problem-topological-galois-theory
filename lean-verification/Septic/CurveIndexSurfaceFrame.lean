import Septic.CurveIndexSurfaceShift

/-! Записка 04. §7. Сечение с тремя независимыми параметрами базы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {A : FrameMatrix M}

def frameRows (A : FrameMatrix M) (p : Fin 3 × FrameSlot) := A (p.1.castAdd 4,p.2)

noncomputable def frameForms (V : Matrix (Fin 7) (Fin 7) k) (q : Fin 3 → k) :
    FrameSlot → MvPolynomial (Fin 7) k :=
  Sum.elim (chartForms V (q 0)) (fun l : Fin 2 => C (q l.succ))

theorem frame_independent (hi : AlgebraicIndependent k A) :
    AlgebraicIndependent k (frameRows A) := by
  apply hi.comp (fun p : Fin 3 × FrameSlot => (p.1.castAdd 4,p.2))
  rintro ⟨i,l⟩ ⟨j,r⟩ h
  exact Prod.ext (Fin.ext (congrArg (fun p : Fin 7 × FrameSlot => p.1.val) h))
    (congrArg (fun p : Fin 7 × FrameSlot => p.2) h)

theorem frame_equations (A : FrameMatrix M) (V : Matrix (Fin 7) (Fin 7) k)
    (q : Fin 3 → k) (x : Fin 7 → M) (i : Fin 3) :
    (∑ l, frameRows A (i,l)*aeval x (frameForms V q l)) =
      ∑ l, threeRows (shortFrame A (algebraMap k M ∘ q)) (i,l)*aeval x (chartForms V (q 0) l) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option
    (fun l => threeRows (shortFrame A (algebraMap k M ∘ q)) (i,l)*aeval x (chartForms V (q 0) l))]
  simp only [frameRows,threeRows,shortFrame,frameChange,frameShift,frameForms,Sum.elim_inl,
    Sum.elim_inr,chartForms,aeval_C,map_one,mul_one,Function.comp_apply]
  exact add_right_comm _ _ _

theorem frame_solutions (A : FrameMatrix M) (V : Matrix (Fin 7) (Fin 7) k) (q : Fin 3 → k) :
    coneSolutions 4 (frameForms V q) (frameRows A) (.inl none) =
      coneSolutions 4 (chartForms V (q 0)) (threeRows (shortFrame A (algebraMap k M ∘ q))) none := by
  ext x
  simp only [coneSolutions,Set.mem_setOf,Meets,frame_equations]
  rfl

theorem frame_count [CharZero k] [IsAlgClosed M] (hi : AlgebraicIndependent k A)
    (hv : IsUnit V.det) (q : Fin 3 → k) :
    Nat.card (coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) = 24 := by
  rw [frame_solutions]
  exact (rows_count (short_independent hi q) hv (q 0)).2

end Septic.CurveIndex
