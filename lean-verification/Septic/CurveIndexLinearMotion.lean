import Septic.CurveIndexLinearRootOrbit
import Septic.CurveIndexLinearTransport
import Septic.GeometricAction

/-! Записка 04. §7, лемма 4. Сопряжённость делает возможным подъём, фиксирующий Vx. -/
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

theorem resolved_motion [CharZero M] [IsAlgClosed C₀] [IsAlgClosed F] [IsAlgClosed M]
    (hp : P.IsPrime) (hd : BoundedCoordinates (d+1) (vanishingIdeal F (zeroLocus M P)))
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit W.det) (hq : AlgebraicIndependent F q)
    (hV : ∀ g i j, σ g (changeMatrix E W i j) =
      ∑ l, changeMatrix E W i l * algebraMap C₀ E (R g l j))
    (hs : ∀ g i, σ g (algebraMap k E (q i)) = algebraMap k E (q i))
    (hb : ∀ g z, z ∈ zeroLocus M P → changeMatrix M (R g) *ᵥ z ∈ zeroLocus M P)
    (hx : x ∈ cutPoints P W q A) (g : G) :
    ∃ τ : M ≃+* M, (∀ a, τ (algebraMap E M a) = algebraMap E M (σ g a)) ∧
      ∀ i, τ ((changeMatrix M (changeMatrix E W) *ᵥ x) i) =
        (changeMatrix M (changeMatrix E W) *ᵥ x) i := by
  obtain ⟨r,hr⟩ := ambient_extension (IsScalarTower.toAlgHom C₀ E M) (σ g)
  have he (a : E) : r (algebraMap E M a) = algebraMap E M (σ g a) := hr a
  obtain ⟨b,hb'⟩ := resolved_orbit hp hd hg ht ha hi hv hq hx
    (transport_cut ha hx he (hV g) (hs g) (hb g))
  let V := changeMatrix E W
  have hu := fixed_vector b V x
  rw [hb',← transport_vector he (hV g)] at hu
  refine ⟨r.toRingEquiv.trans b.symm.toRingEquiv,fun a => ?_,fun i => ?_⟩
  · exact (congrArg b.symm (he a)).trans (b.symm.commutes _)
  exact b.symm_apply_eq.mpr (congrFun hu i).symm

end Septic.CurveIndex
