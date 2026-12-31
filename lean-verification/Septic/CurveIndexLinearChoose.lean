import Septic.CurveIndexLinearSmall
import Septic.CurveIndexLinearSmallConstants
import Septic.MotionsMatrixBasis
import Septic.MotionsStableModel

/-! Записка 04. §7, лемма 4. Выбор констант линейной системы при произвольном действии. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E I G : Type} [Field C₀] [Field E] [Algebra C₀ E] [Group G]
    [Fintype I] [DecidableEq I] {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀}
    {P : Ideal (MvPolynomial I C₀)} {d δ : ℕ}
variable {V : Matrix I I E} {q : Fin (d+1) → E} {S : Set E}
open Motions

theorem choose_linear [Finite G] [CharZero C₀] [IsAlgClosed C₀] [Algebra ℚ C₀]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ C₀) (hE : (⊤ : IntermediateField C₀ E).FG)
    (hp : P.IsPrime) (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1))
    (hδ : SectionDegree P d δ) (hb : LinearStable R P)
    (hv : IsUnit V.det) (hq : AlgebraicIndependent C₀ q)
    (hV : ∀ g i j, σ g (V i j) = ∑ l, V i l * algebraMap C₀ E (R g l j))
    (hs : ∀ g i, σ g (q i) = q i) :
    LinearSection σ R P δ := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap C₀ E).injective
  letI : Algebra ℚ E := ((algebraMap C₀ E).comp (algebraMap ℚ C₀)).toAlgebra
  letI : IsScalarTower ℚ C₀ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨T,ht,hT⟩ := field_of_definition hp hr
  let B (p : I × I) := V p.1 p.2
  obtain ⟨S,hS,hm,he,_⟩ := stable_model σ hE
    (((Set.finite_range B).union (Set.finite_range q)).union (ht.image (algebraMap C₀ E)))
  obtain ⟨F,_,_,_,_,_,u,hu,ha⟩ := countable_constants hk hS
  obtain ⟨K,_,_,_,_,_,_,_,_,v,ht',ha'⟩ :=
    matrix_basis (Fin (d+1) × (Option I ⊕ Fin (d+1))) hu ha
  have hd : CutDefined K P (d+1) := by
    apply hT
    intro a h
    exact common_constants ht' ha' (subset_adjoin K S (hm (Or.inr ⟨a,h,rfl⟩)))
  exact small_linear hp hr hδ hb hd he
    (fun i j => hm (Or.inl (Or.inl ⟨(i,j),rfl⟩)))
    (fun i => hm (Or.inl (Or.inr ⟨i,rfl⟩))) ht' ha' hv hq hV hs

end Septic.CurveIndex
