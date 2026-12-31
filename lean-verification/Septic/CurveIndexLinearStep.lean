import Septic.CurveIndexLinearChoose
import Septic.CurveIndexLinearGalois
import Septic.MotionsLiftAction
import Septic.DiagonalField

/-! Записка 04. §7, лемма 4. Для любой конечной группы и произвольной степени получено линейно несвязанное расширение. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E I G : Type} [Field C₀] [Field E] [Algebra C₀ E] [Group G]
    [Fintype I] [DecidableEq I] {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀}
    {P : Ideal (MvPolynomial I C₀)} {d δ : ℕ}
open Module Motions
variable {K : Type} [Field K] [Algebra C₀ K] [Algebra K E] [IsScalarTower C₀ K E]

def LinearStep (α : G ≃* (E ≃ₐ[K] E)) (R : G →* Matrix I I C₀)
    (P : Ideal (MvPolynomial I C₀)) (δ : ℕ) : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : Algebra C₀ N) (_ : Algebra E N) (_ : Algebra K N)
    (_ : IsScalarTower C₀ E N) (_ : IsScalarTower K E N)
    (D : IntermediateField K N) (π : G ≃* (N ≃ₐ[D] N)) (w : I → N),
    finrank K D = δ ∧ finrank E N = δ ∧ MeetInBase K E D N ∧
    adjoin D (Set.range (algebraMap E N)) = ⊤ ∧ IsGalois D N ∧
    (∀ g a, π g (algebraMap E N a) = algebraMap E N (α g a)) ∧
    (∀ g, π g ∘ w = changeMatrix N (R g⁻¹) *ᵥ w) ∧ adjoin E (Set.range w) = ⊤ ∧
    RingHom.ker (aeval w : MvPolynomial I C₀ →ₐ[C₀] N) = P

theorem linear_step [Finite G] [IsGalois K E] [CharZero C₀] [IsAlgClosed C₀] [Algebra ℚ C₀]
    (α : G ≃* (E ≃ₐ[K] E))
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ C₀) (hE : (⊤ : IntermediateField C₀ E).FG)
    (hp : P.IsPrime) (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1))
    (hδ : SectionDegree P d δ) (hb : LinearStable R P)
    {q : Fin (d+1) → K} (hq : AlgebraicIndependent C₀ q) :
    LinearStep α R P δ := by
  letI := Fintype.ofFinite G
  letI := Finite.of_equiv G α.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K E
  let τ : G →* (E ≃ₐ[C₀] E) := {
    toFun g := (α g).restrictScalars C₀
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  obtain ⟨V,hv,hV⟩ := galois_basis α R
  have hq' := hq.map' (f:=IsScalarTower.toAlgHom C₀ K E) (algebraMap K E).injective
  obtain ⟨N,_,_,_,_,ρ,w,hd,hρ,hw,ht,hc⟩ :=
    choose_linear (σ:=τ) hk hE hp hr hδ hb hv hq' hV (fun g i => (α g).commutes (q i))
  letI : Algebra K N := ((algebraMap E N).comp (algebraMap K E)).toAlgebra
  letI : IsScalarTower K E N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional E N := finite_of_finrank_pos (by rw [hd];exact hδ.1)
  letI := FiniteDimensional.trans K E N
  obtain ⟨γ,hg,hγ⟩ := Motions.lift_action α ρ hρ
  obtain ⟨π,hπ⟩ := diagonal_action α γ hg
  refine ⟨N,_,_,_,_,inferInstance,inferInstance,_,π,w,(diagonal_degree α γ hg).trans hd,hd,
    diagonal_meet α γ hg,diagonal_generate α γ hg,galois_fixed _,
    fun g a => (hπ g _).trans (hg g a),?_,ht,hc⟩
  intro g
  exact (funext fun i => (hπ g (w i)).trans (hγ g _)).trans (hw g)

end Septic.CurveIndex
