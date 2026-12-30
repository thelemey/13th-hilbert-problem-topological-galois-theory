import Septic.CurveIndexSurfaceRootMotion
import Septic.CurveIndexSurfaceRootDominance
import Septic.CurveIndexSurfacePermutedAction

/-! Записка 04. §7. Поле точки с поднятым действием и точным идеалом соотношений. -/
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
variable {G : Type} [Group G] {σ : G →* (E ≃ₐ[C₀] E)} {π : G →* Equiv.Perm (Fin 7)}

def SurfaceSection (σ : G →* (E ≃ₐ[C₀] E)) (π : G →* Equiv.Perm (Fin 7)) : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : Algebra C₀ N) (_ : Algebra E N) (_ : IsScalarTower C₀ E N)
    (ρ : G →* (N ≃ₐ[C₀] N)) (w : Fin 7 → N),
    Module.finrank E N = 24 ∧ (∀ g a, ρ g (algebraMap E N a) = algebraMap E N (σ g a)) ∧
    (∀ g i, ρ g (w i) = w (π g i)) ∧ adjoin E (Set.range w) = ⊤ ∧
    RingHom.ker (aeval w : RootRing C₀ 7 →ₐ[C₀] N) = coneIdeal C₀ 4 3

theorem root_section [CharZero k] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [IsAlgClosed C₀]
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : frameRows A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hV : ∀ g i j, σ g (algebraMap k E (V i j)) = algebraMap k E (V i (π g j)))
    (hs : ∀ g i, σ g (algebraMap k E (q i)) = algebraMap k E (q i)) :
    SurfaceSection σ π := by
  have hc := frame_count hi hv q
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) by omega)).1
  let D := adjoin E (Set.range x)
  obtain ⟨ρ,hρ,hw⟩ := permuted_action (x:=x) σ π (fun g =>
    root_motion hg ht ha hi hv hq hx (hV g) (hs g))
  refine ⟨D,_,_,_,inferInstance,ρ,innerPoint E x,(root_degree hg ht ha hi hv hq hx).2,
    hρ,hw,inner_generate E x,?_⟩
  let e : D →ₐ[C₀] M := (D.restrictScalars C₀).val
  rw [← (root_cone ht ha hi hq hx).2]
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,← map_eq_zero_iff e e.injective,comp_aeval_apply]
  rfl

end Septic.CurveIndex
