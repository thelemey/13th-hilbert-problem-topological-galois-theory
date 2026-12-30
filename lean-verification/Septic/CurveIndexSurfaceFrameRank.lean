import Septic.CurveIndexSurfaceFrame
import Septic.CurveIndexSurfaceAffineDegree

/-! Записка 04. §7. Расширенная линейная система сохраняет степень 24. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {A : FrameMatrix M}

open Cardinal
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem frame_rank (hq : AlgebraicIndependent F q) (hv : IsUnit V.det)
    (hz : (3 : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range x))) :
    (3 : Cardinal)+1 ≤ imageDimension F (fun p => aeval x (frameForms V q p)) (.inl none) := by
  have he := chart_rank (r:=3) (hq.transcendental 0) hv (z:=x) (by simpa using hz)
  let a := fun p => aeval x (chartForms V (q 0) p) / aeval x (chartForms V (q 0) none)
  let b := fun p => aeval x (frameForms V q p) / aeval x (frameForms V q (.inl none))
  have hl : adjoin F (Set.range a) ≤ adjoin F (Set.range b) :=
    adjoin.mono F _ _ (by rintro _ ⟨i,rfl⟩;exact ⟨.inl i,rfl⟩)
  exact (show (3:Cardinal)+1 ≤ Algebra.trdeg F (adjoin F (Set.range a)) by
    simpa [imageDimension,a] using he).trans (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective)

theorem frame_degree [CharZero k] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) :
    let D := geometricBase F k (frameRows A)
    FiniteDimensional D (adjoin D (Set.range x)) ∧ Module.finrank D (adjoin D (Set.range x)) = 24 := by
  obtain ⟨h,hj,hz⟩ := hx
  have hr := Meets.cone_rank (m:=4) (r:=3) h hj hz (frame_independent hi)
  have he := Meets.geometric_length (m:=4) (r:=3) h hj hz (frame_independent hi)
    (fun D hD => by
      letI : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
      exact surface_prime D) (F:=F)
    (by simpa using frame_rank hq hv (x:=x) (by simpa using hr.ge))
  rwa [frame_count hi hv q] at he

end Septic.CurveIndex
