import Septic.CurveIndexSurfaceRows

/-! Записка 04. §7. Две дополнительные координаты базы в свободном члене. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}

abbrev FrameSlot := Option (Option (Fin 7)) ⊕ Fin 2
abbrev FrameMatrix (M : Type) := Fin 7 × FrameSlot → M

def frameShift (A : FrameMatrix M) (q : Fin 3 → M) (i : Fin 7) : M :=
  ∑ l : Fin 2, A (i,.inr l) * q l.succ

def frameChange (A : FrameMatrix M) (q : Fin 3 → M) : FrameMatrix M
  | (i,.inl none) => A (i,.inl none) + frameShift A q i
  | (i,.inl (some j)) => A (i,.inl (some j))
  | (i,.inr l) => A (i,.inr l)

def shortFrame (A : FrameMatrix M) (q : Fin 3 → M)
    (p : Fin 7 × Option (Option (Fin 7))) : M := frameChange A q (p.1,.inl p.2)

variable {A : FrameMatrix M}

theorem frame_change_independent (hi : AlgebraicIndependent k A) (q : Fin 3 → k) :
    AlgebraicIndependent k (frameChange A (algebraMap k M ∘ q)) := by
  let v := algebraMap k M ∘ q
  let D := adjoin k (Set.range (frameChange A v))
  have hm (p) : frameChange A v p ∈ D := subset_adjoin _ _ (Set.mem_range_self p)
  apply HasseWitt.independent_generators hi
  rintro ⟨i,(u|l)⟩
  · cases u with
    | none =>
      have hs : frameShift A v i ∈ D := D.sum_mem (fun l _ =>
        D.mul_mem (hm (i,.inr l)) (D.algebraMap_mem (q l.succ)))
      have hh := D.sub_mem (hm (i,.inl none)) hs
      rwa [frameChange,add_sub_cancel_right] at hh
    | some j => exact hm (i,.inl (some j))
  exact hm (i,.inr l)

theorem short_independent (hi : AlgebraicIndependent k A) (q : Fin 3 → k) :
    AlgebraicIndependent k (shortFrame A (algebraMap k M ∘ q)) := by
  apply (frame_change_independent hi q).comp
    (fun p : Fin 7 × Option (Option (Fin 7)) => (p.1,.inl p.2))
  rintro ⟨i,l⟩ ⟨j,r⟩
  simp

end Septic.CurveIndex
