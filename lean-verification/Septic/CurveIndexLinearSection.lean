import Septic.CurveIndexLinearMotion
import Septic.CurveIndexLinearRootLength
import Septic.CurveIndexLinearAction
import Septic.CurveIndexLinearTarget

/-! Записка 04. §7, лемма 4. Поле одной точки одновременно реализует нужную степень, действие и доминантность. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {d : ℕ} {W : Matrix I I k} {q : Fin (d+1) → k} {x : I → M}
    {A : Fin (d+1) × (Option I ⊕ Fin (d+1)) → M}
variable {E : Type} [Field E] [Algebra E M] [Algebra k E] [IsScalarTower k E M]
    {a : Fin (d+1) × (Option I ⊕ Fin (d+1)) → E}
variable {C₀ F : Type} [Field C₀] [Field F] [Algebra C₀ E] [Algebra C₀ M] [IsScalarTower C₀ E M]
    [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {P : Ideal (MvPolynomial I C₀)} {δ : ℕ}
open Motions Cardinal
variable [Algebra F C₀] [IsScalarTower F C₀ M]
    {v : Fin (d+1) × (Option I ⊕ Fin (d+1)) → C₀}
    {G : Type} [Group G] {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀}

theorem resolved_section [CharZero M] [IsAlgClosed C₀] [IsAlgClosed F] [IsAlgClosed M]
    (hp : P.IsPrime) (hd : BoundedCoordinates (d+1) (vanishingIdeal F (zeroLocus M P)))
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit W.det) (hq : AlgebraicIndependent F q)
    (hV : ∀ g i j, σ g (changeMatrix E W i j) =
      ∑ l, changeMatrix E W i l * algebraMap C₀ E (R g l j))
    (hs : ∀ g i, σ g (algebraMap k E (q i)) = algebraMap k E (q i))
    (hb : ∀ g z, z ∈ zeroLocus M P → changeMatrix M (R g) *ᵥ z ∈ zeroLocus M P)
    (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1))
    (hδ : 0 < δ) (hc : Nat.card (cutPoints P W q A) = δ) :
    LinearSection σ R P δ := by
  have hn := hc.symm ▸ hδ
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hn).1
  let D := adjoin E (Set.range x)
  obtain ⟨ρ,hρ,hw⟩ := vector_action (x:=x) (change_regular E hv) hV
    (resolved_motion hp hd hg ht ha hi hv hq hV hs hb hx)
  refine ⟨D,_,_,_,inferInstance,ρ,innerPoint E x,
    (resolved_degree hp hd hg ht ha hi hv hq hx hn).trans hc,hρ,hw,inner_generate E x,?_⟩
  let e : D →ₐ[C₀] M := (D.restrictScalars C₀).val
  rw [← resolved_relations hp hr hd ht ha hi hq hx]
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,← map_eq_zero_iff e e.injective,comp_aeval_apply]
  rfl

end Septic.CurveIndex
