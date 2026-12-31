import Septic.CurveIndexLinearDefinition
import Septic.CurveIndexLinearSection
import Septic.CurveIndexSurfaceCompletion

/-! Записка 04. §7, лемма 4. Сечение над выбранным малым полем и перенос к исходным константам. -/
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
variable {k : Type} [Field k] [Algebra F k] [Algebra k E] [IsScalarTower F k E]
    {W : Matrix I I k} {q : Fin (d+1) → k}

theorem model_linear [CharZero E] [IsAlgClosed F] [IsAlgClosed C₀]
    (hp : P.IsPrime) (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1))
    (hδ : SectionDegree P d δ) (hb : LinearStable R P) (hd : CutDefined F P (d+1))
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : AlgebraicIndependent k (algebraMap C₀ E ∘ v))
    (hv : IsUnit W.det) (hq : AlgebraicIndependent F q)
    (hV : ∀ g i j, σ g (changeMatrix E W i j) =
      ∑ l, changeMatrix E W i l * algebraMap C₀ E (R g l j))
    (hs : ∀ g i, σ g (algebraMap k E (q i)) = algebraMap k E (q i)) :
    LinearSection σ R P δ := by
  obtain ⟨M,_,_,_,u,hu⟩ := extra_variables E (Fin (d+1) × Option I)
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
  let A := algebraMap C₀ M ∘ v
  have hi : AlgebraicIndependent k A := ha.map' (f:=IsScalarTower.toAlgHom k E M)
    (algebraMap E M).injective
  obtain ⟨hm,he⟩ := hd M
  exact resolved_section hp hm hg ht (A:=A) rfl hi hv hq hV hs (hb M) hr hδ.1
    (cut_length hδ ha hv q hu he)

end Septic.CurveIndex
