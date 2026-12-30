import Septic.CurveIndexSurfaceFrame
import Mathlib.RingTheory.Localization.Integral

/-! Записка 04. §7. Дополнение трёх строк независимыми строками во вспомогательном расширении. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Motions
open scoped Classical Matrix
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] {v : Fin 3 × FrameSlot → E}

theorem extra_variables (E I : Type) [Field E] :
    ∃ (M : Type) (_ : Field M) (_ : IsAlgClosed M) (_ : Algebra E M) (u : I → M),
      AlgebraicIndependent E u := by
  let R := MvPolynomial I E
  let L := FractionRing R
  let M := AlgebraicClosure L
  have hi := (MvPolynomial.algebraicIndependent_X I E).map'
    (f:=IsScalarTower.toAlgHom E R L) (IsFractionRing.injective _ _)
  exact ⟨M,_,inferInstance,_,_,hi.map' (f:=IsScalarTower.toAlgHom E L M) (algebraMap L M).injective⟩

def rowChoice (p : Fin 7 × FrameSlot) : (Fin 7 × FrameSlot) ⊕ (Fin 3 × FrameSlot) :=
  if h : p.1.val < 3 then .inr (⟨p.1.val,h⟩,p.2) else .inl p

theorem row_choice_injective : Function.Injective rowChoice := by
  let f : (Fin 7 × FrameSlot) ⊕ (Fin 3 × FrameSlot) → Fin 7 × FrameSlot :=
    Sum.elim id fun p => (p.1.castAdd 4,p.2)
  have he : Function.LeftInverse f rowChoice := by
    intro p
    unfold rowChoice
    split <;> rfl
  exact he.injective

theorem complete_frame (hv : AlgebraicIndependent k v) {u : FrameMatrix M}
    (hu : AlgebraicIndependent E u) :
    ∃ A : FrameMatrix M, AlgebraicIndependent k A ∧ frameRows A = algebraMap E M ∘ v := by
  refine ⟨_,(hv.sumElim_comp hu).comp rowChoice row_choice_injective,?_⟩
  funext p
  have h : (p.1.castAdd 4).val < 3 := p.1.isLt
  simp only [frameRows,Function.comp_apply,rowChoice,dif_pos h,Sum.elim_inr]
  rfl

end Septic.CurveIndex
