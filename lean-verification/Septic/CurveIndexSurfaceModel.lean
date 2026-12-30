import Septic.CurveIndexSurfaceSection
import Septic.CurveIndexSurfaceCompletion

/-! Записка 04. §7. Три строки с коэффициентами в исходных константах и вспомогательные переменные. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {F k C₀ E G : Type} [Field F] [Field k] [Field C₀] [Field E] [Group G]
    [Algebra F k] [Algebra F C₀] [Algebra C₀ E] [Algebra k E] [Algebra F E]
    [IsScalarTower F C₀ E] [IsScalarTower F k E]
    {v : Fin 3 × FrameSlot → C₀} {q : Fin 3 → k} {V : Matrix (Fin 7) (Fin 7) k}
    {σ : G →* (E ≃ₐ[C₀] E)} {π : G →* Equiv.Perm (Fin 7)}

theorem model_section [CharZero E] [IsAlgClosed F] [IsAlgClosed C₀]
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : AlgebraicIndependent k (algebraMap C₀ E ∘ v))
    (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hV : ∀ g i j, σ g (algebraMap k E (V i j)) = algebraMap k E (V i (π g j)))
    (hs : ∀ g i, σ g (algebraMap k E (q i)) = algebraMap k E (q i)) :
    SurfaceSection σ π := by
  obtain ⟨M,_,_,_,u,hu⟩ := extra_variables E (Fin 7 × FrameSlot)
  letI : Algebra C₀ M := ((algebraMap E M).comp (algebraMap C₀ E)).toAlgebra
  letI : Algebra k M := ((algebraMap E M).comp (algebraMap k E)).toAlgebra
  letI : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=C₀) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=k) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=C₀) (A:=M) fun a => by
    rw [IsScalarTower.algebraMap_apply F E M,IsScalarTower.algebraMap_apply F C₀ E];rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=k) (A:=M) fun a => by
    rw [IsScalarTower.algebraMap_apply F E M,IsScalarTower.algebraMap_apply F k E];rfl
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  letI : CharZero k := RingHom.charZero (algebraMap k E)
  obtain ⟨A,hi,hA⟩ := complete_frame ha hu
  have he : frameRows A = algebraMap C₀ M ∘ v := hA
  exact root_section hg ht he hi hv hq hV hs

end Septic.CurveIndex
