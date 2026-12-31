import Septic.CurveIndexLinearExtend
import Septic.CurveIndexLinearImage
import Septic.CurveIndexLinearLength
import Septic.MotionsRecoverMotion

/-! Записка 04. §7, лемма 4. Все точки общего сечения сопряжены над исходным полем. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 2500000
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

theorem resolved_orbit [CharZero M] [IsAlgClosed C₀] [IsAlgClosed F] [IsAlgClosed M]
    (hp : P.IsPrime) (hd : BoundedCoordinates (d+1) (vanishingIdeal F (zeroLocus M P)))
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit W.det) (hq : AlgebraicIndependent F q)
    {y : I → M} (hx : x ∈ cutPoints P W q A) (hy : y ∈ cutPoints P W q A) :
    ∃ σ : M ≃ₐ[E] M, σ ∘ x = y := by
  have hr := cut_image (r:=d+1) (W:=W) (x:=x) (A:=A) (q:=q) hx.2 hi hv hq ⟨0,Nat.succ_pos d⟩
  obtain ⟨τ,hτ⟩ := Meets.affine_orbit (F:=F) (H:=cutForms W q) (r:=d+1) hx.2 (j:=.inl none) (by simp [cutForms])
    hy.2 (by simp [cutForms]) hi hp hd hx.1 hy.1 hr
  let L := cutBase k A
  let D := geometricBase F k A
  have hc (a : k) : τ (algebraMap k M a) = algebraMap k M a :=
    τ.commutes (algebraMap L D (algebraMap k L a))
  have hb (b : M) (h : IsAlgebraic (cutBase F (algebraMap C₀ M ∘ v)) b) : τ b = b := by
    rw [← ha] at h
    exact τ.commutes (⟨b,subset_adjoin L {u : M | IsAlgebraic (cutBase F A) u} h⟩ : D)
  have he (a : E) : τ.toRingEquiv (algebraMap E M a) = algebraMap E M a :=
    recover_motion hg ht (u:=AlgEquiv.refl) (s:=AlgEquiv.refl)
      (fun _ => rfl) τ.toRingEquiv hc hb a
  exact ⟨AlgEquiv.ofRingEquiv he,hτ⟩

end Septic.CurveIndex
