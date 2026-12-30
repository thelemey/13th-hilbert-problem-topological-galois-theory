import Septic.CurveIndexSurfaceRootDegree

/-! Записка 04. §7. Подъём одной перестановки с заданным действием на корнях. -/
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
variable {π : Equiv.Perm (Fin 7)} {σ : E ≃ₐ[C₀] E}

theorem root_motion [CharZero k] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : frameRows A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none))
    (hV : ∀ i j, σ (algebraMap k E (V i j)) = algebraMap k E (V i (π j)))
    (hs : ∀ i, σ (algebraMap k E (q i)) = algebraMap k E (q i)) :
    ∃ τ : M ≃ₐ[C₀] M, (∀ a, τ (algebraMap E M a) = algebraMap E M (σ a)) ∧
      ∀ i, τ (x i) = x (π i) := by
  obtain ⟨r,hr⟩ := ambient_extension (IsScalarTower.toAlgHom C₀ E M) σ
  have he (a : E) : r (algebraMap E M a) = algebraMap E M (σ a) := hr a
  have h₁ (i j) : r.symm.toRingEquiv (algebraMap k M (V i (π j))) = algebraMap k M (V i j) := by
    apply r.symm_apply_eq.mpr
    rw [IsScalarTower.algebraMap_apply k E M,IsScalarTower.algebraMap_apply k E M,he,hV]
  have h₂ (i) : r.symm.toRingEquiv (algebraMap k M (q i)) = algebraMap k M (q i) := by
    apply r.symm_apply_eq.mpr
    rw [IsScalarTower.algebraMap_apply k E M,he,hs]
  have h₃ (p) : r.symm.toRingEquiv (frameRows A p) = frameRows A p := by
    rw [ha,Function.comp_apply]
    exact r.symm.commutes _
  obtain ⟨b,hb⟩ := real_orbit hg ht ha hi hv hq hx (frame_transport (π:=π)
    (τ:=r.symm.toRingEquiv) h₁ h₂ h₃ hx)
  refine ⟨(b.restrictScalars C₀).trans r,fun a => ?_,fun i => ?_⟩
  · exact (congrArg r (b.commutes a)).trans (he a)
  exact (congrArg r (congrFun hb i)).trans (r.apply_symm_apply _)

end Septic.CurveIndex
