import Septic.CurveIndexLinearForms
import Septic.CurveIndexSurfaceImage
import Septic.CurveIndexSurfaceFreeColumn

/-! Записка 04. §7, лемма 4. Образ линейной системы имеет размерность хотя бы r + 1. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {r : ℕ} {W : Matrix I I k} {q : Fin r → k} {x : I → M}
    {A : Fin r × (Option I ⊕ Fin r) → M}
open Cardinal Motions
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem cut_image (h : Meets (cutForms W q) A x) (hi : AlgebraicIndependent k A)
    (hv : IsUnit W.det) (hq : AlgebraicIndependent F q) (i : Fin r) :
    (r : Cardinal)+1 ≤ imageDimension F (fun l => aeval x (cutForms W q l)) (.inl none) := by
  have hn : aeval x (cutForms W q (.inl none)) ≠ 0 := by simp [cutForms]
  have hr := h.rank_lower hn hi
  rw [mk_fin] at hr
  have he := chart_rank (hq.transcendental i) hv hr
  let a := fun p => aeval x (chartForms W (q i) p) / aeval x (chartForms W (q i) none)
  let b := fun p => aeval x (cutForms W q p) / aeval x (cutForms W q (.inl none))
  have hl : adjoin F (Set.range a) ≤ adjoin F (Set.range b) := by
    apply adjoin.mono
    rintro _ ⟨_|(_|j),rfl⟩
    · exact ⟨.inl none,rfl⟩
    · exact ⟨.inr i,rfl⟩
    exact ⟨.inl (some j),rfl⟩
  exact he.trans (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective)

end Septic.CurveIndex
