import Septic.CurveIndexSurfaceDominance
import Septic.CurveIndexSurfaceFrameRank

/-! Записка 04. §7. Три независимые координаты точки после фиксации матрицы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Fin 3 × FrameSlot → M} {A : FrameMatrix M}

def parameterSlots : Fin 3 → {l : FrameSlot // l ≠ .inl none} :=
  Fin.cons ⟨.inl (some none),by simp⟩ (fun i : Fin 2 => ⟨.inr i,by simp⟩)

theorem frame_dominance [CharZero M] (hi : AlgebraicIndependent k B) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) B (.inl none)) :
    ∃ t : Fin 3 ↪ Fin 7, AlgebraicIndependent (cutBase F B) (x ∘ t) := by
  refine Meets.dominance (r:=3) (m:=4) hx.1 ?_ hx.2.2 hi (s:=parameterSlots) hq ?_
  · simp [frameForms,chartForms]
  intro i
  cases i using Fin.cases <;> simp [parameterSlots,frameForms,chartForms]

theorem frame_cone [CharZero M] [IsAlgClosed M] (hi : AlgebraicIndependent k B) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) B (.inl none)) :
    let D := algebraicClosure (cutBase F B) M
    Algebra.trdeg D (adjoin D (Set.range x)) = 3 ∧
      RingHom.ker (aeval x : RootRing D 7 →ₐ[D] M) = coneIdeal D 4 3 := by
  intro D
  obtain ⟨t,ht⟩ := frame_dominance hi hq hx
  have he := cone_dominant (r:=3) (m:=4) hx.2.2 ht.algebraicClosure
  letI : CharZero D := RingHom.charZero (algebraMap D M)
  letI : IsAlgClosed D := (algebraicClosure.isAlgClosure (cutBase F B) M).isAlgClosed
  exact ⟨by simpa using he,cone_generic (surface_prime D) hx.2.2 he.ge⟩

end Septic.CurveIndex
