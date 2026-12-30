import Septic.CurveIndexSurfaceModel

/-! Записка 04. §7. Транспонированная матрица Вандермонда над полем определения семи меток. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Motions
open scoped Classical Matrix IntermediateField
variable {F C₀ E G : Type} [Field F] [Field C₀] [Field E] [Group G]
    [Algebra F C₀] [Algebra C₀ E] [Algebra F E] [IsScalarTower F C₀ E]
    {v : Fin 3 × FrameSlot → C₀} {q : Fin 3 → E} {x : Fin 7 → E} {S : Set E}
    {σ : G →* (E ≃ₐ[C₀] E)} {π : G →* Equiv.Perm (Fin 7)}

theorem small_section [CharZero E] [IsAlgClosed F] [IsAlgClosed C₀]
    (he : adjoin C₀ S = ⊤) (hx : Set.range x ⊆ S) (hu : Set.range q ⊆ S)
    (ht : IsTranscendenceBasis F v) (ha : AlgebraicIndependent (adjoin F S) (algebraMap C₀ E ∘ v))
    (hi : Function.Injective x) (hq : AlgebraicIndependent C₀ q)
    (hp : ∀ g i, σ g (x i) = x (π g i)) (hs : ∀ g i, σ g (q i) = q i) :
    SurfaceSection σ π := by
  let L := adjoin F S
  let y (i) : L := ⟨x i,subset_adjoin F S (hx (Set.mem_range_self i))⟩
  let t (i) : L := ⟨q i,subset_adjoin F S (hu (Set.mem_range_self i))⟩
  have hy : Function.Injective y := fun _ _ h => hi (congrArg Subtype.val h)
  have hg : adjoin C₀ (Set.range (algebraMap L E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← he]
    exact adjoin.mono C₀ _ _ fun b h => ⟨⟨b,subset_adjoin F S h⟩,rfl⟩
  have hq' : AlgebraicIndependent F t :=
    AlgebraicIndependent.of_comp L.val (hq.restrictScalars (algebraMap F C₀).injective)
  let V := (vandermonde y)ᵀ
  have hv : IsUnit V.det := by
    unfold V
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hy)
  refine model_section hg ht ha hv hq' ?_ hs
  intro g i j
  simp only [V,transpose_apply,vandermonde_apply,map_pow]
  exact congrArg (fun a : E => a ^ i.val) (hp g j)

end Septic.CurveIndex
