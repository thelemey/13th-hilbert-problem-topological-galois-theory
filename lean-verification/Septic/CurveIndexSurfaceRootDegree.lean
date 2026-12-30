import Septic.CurveIndexSurfaceReturn
import Septic.CurveIndexSurfacePermute
import Septic.CurveIndexSurfaceOrbitLength

/-! Записка 04. §7. Точная степень 24 над исходным полем корней. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Fin 3 × FrameSlot → M} {A : FrameMatrix M}
variable {C₀ E : Type} [Field C₀] [Field E] [Algebra F C₀] [Algebra C₀ E]
    [Algebra k E] [Algebra E M] [Algebra C₀ M] [IsScalarTower F C₀ M]
    [IsScalarTower C₀ E M] [IsScalarTower k E M] {v : Fin 3 × FrameSlot → C₀}

theorem root_degree [CharZero k] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : frameRows A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) :
    FiniteDimensional E (adjoin E (Set.range x)) ∧ Module.finrank E (adjoin E (Set.range x)) = 24 := by
  let S := coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)
  have he : Nat.card S = 24 := frame_count hi hv q
  letI : CharZero E := RingHom.charZero (algebraMap E M)
  have hh (σ : M ≃ₐ[E] M) : σ ∘ x ∈ S := by
    have hc (a : k) : σ.toRingEquiv (algebraMap k M a) = algebraMap k M a := by
      rw [IsScalarTower.algebraMap_apply k E M]
      exact σ.commutes _
    have hb (p) : σ.toRingEquiv (frameRows A p) = frameRows A p := by
      rw [ha,Function.comp_apply,IsScalarTower.algebraMap_apply C₀ E M]
      exact σ.commutes _
    exact frame_transport (π:=Equiv.refl _) (τ:=σ.toRingEquiv) (fun i j => hc (V i j))
      (fun i => hc (q i)) hb hx
  have hh' := single_orbit (show 0 < Nat.card S by omega) hh
    (fun _ hy => real_orbit hg ht ha hi hv hq hx hy)
  rwa [he] at hh'

end Septic.CurveIndex
