import Septic.CurveIndexLinearModel

/-! Записка 04. §7, лемма 4. Спуск обратимой матрицы и инвариантов в малое поле. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E I G : Type} [Field C₀] [Field E] [Algebra C₀ E] [Group G]
    [Fintype I] [DecidableEq I] {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀}
    {P : Ideal (MvPolynomial I C₀)} {d δ : ℕ}
open Motions Cardinal
variable {F : Type} [Field F] [Algebra F C₀] [Algebra F E] [IsScalarTower F C₀ E]
    {v : Fin (d+1) × (Option I ⊕ Fin (d+1)) → C₀}
variable {V : Matrix I I E} {q : Fin (d+1) → E} {S : Set E}

theorem small_linear [CharZero E] [IsAlgClosed F] [IsAlgClosed C₀]
    (hp : P.IsPrime) (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1))
    (hδ : SectionDegree P d δ) (hb : LinearStable R P) (hd : CutDefined F P (d+1))
    (he : adjoin C₀ S = ⊤) (hx : ∀ i j, V i j ∈ S) (hu : ∀ i, q i ∈ S)
    (ht : IsTranscendenceBasis F v) (ha : AlgebraicIndependent (adjoin F S) (algebraMap C₀ E ∘ v))
    (hv : IsUnit V.det) (hq : AlgebraicIndependent C₀ q)
    (hV : ∀ g i j, σ g (V i j) = ∑ l, V i l * algebraMap C₀ E (R g l j))
    (hs : ∀ g i, σ g (q i) = q i) :
    LinearSection σ R P δ := by
  let L := adjoin F S
  let W := Matrix.of fun i j => (⟨V i j,subset_adjoin F S (hx i j)⟩ : L)
  let t (i) : L := ⟨q i,subset_adjoin F S (hu i)⟩
  have hg : adjoin C₀ (Set.range (algebraMap L E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← he]
    exact adjoin.mono C₀ _ _ fun b h => ⟨⟨b,subset_adjoin F S h⟩,rfl⟩
  have hq' : AlgebraicIndependent F t :=
    AlgebraicIndependent.of_comp L.val (hq.restrictScalars (algebraMap F C₀).injective)
  have hw : IsUnit W.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hh := congrArg L.val hz
    rw [AlgHom.map_det,map_zero] at hh
    exact hv.ne_zero hh
  exact model_linear hp hr hδ hb hd hg ht ha hw hq' hV hs

end Septic.CurveIndex
