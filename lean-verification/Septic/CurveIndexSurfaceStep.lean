import Septic.CurveIndexSurfaceChoose
import Septic.CurveIndexSurfaceProjective
import Septic.MotionsLiftAction
import Septic.DiagonalField

/-! Записка 04. §7. Неподвижное поле, сохранение группы и доминантность на S*. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField Module Cost Motions Torus MvPolynomial
open scoped Classical IntermediateField
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [IsGalois K L] (α : A7 ≃* (L ≃ₐ[K] L))

def SurfaceStep (k : Type) [Field k] [Algebra k L] (α : A7 ≃* (L ≃ₐ[K] L)) : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : Algebra k N) (_ : Algebra L N) (_ : Algebra K N)
    (_ : IsScalarTower k L N) (_ : IsScalarTower K L N)
    (R : IntermediateField K N) (π : A7 ≃* (N ≃ₐ[R] N)) (w : Label → N),
    finrank K R = 24 ∧ finrank L N = 24 ∧ MeetInBase K L R N ∧
    adjoin R (Set.range (algebraMap L N)) = ⊤ ∧ IsGalois R N ∧
    (∀ g a, π g (algebraMap L N a) = algebraMap L N (α g a)) ∧
    (∀ g i, π g (w i) = w (g • i)) ∧ adjoin L (Set.range w) = ⊤ ∧
    RingHom.ker (aeval w : RootRing k 7 →ₐ[k] N) = coneIdeal k 4 3 ∧ Moments 4 w ∧
    (∀ i, w i ≠ 0) ∧ (∀ i, Algebra.trdeg k (generated k (fun j => (w i)⁻¹*w j)) = 2) ∧
    (∀ (g : Equiv.Perm Label) (c : N), (∀ i, w (g i) = c*w i) → g = 1)

theorem surface_step [CharZero k] [IsAlgClosed k] [Algebra ℚ k]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k) (hL : (⊤ : IntermediateField k L).FG)
    {x : Label → L} {q : Fin 3 → K} (hi : Function.Injective x) (hq : AlgebraicIndependent k q)
    (hp : ∀ g i, α g (x i) = x (g • i)) : SurfaceStep k α := by
  let τ : A7 →* (L ≃ₐ[k] L) := {
    toFun g := (α g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  have hq' := hq.map' (f:=IsScalarTower.toAlgHom k K L) (algebraMap K L).injective
  obtain ⟨N,_,_,_,_,ρ,w,hd,hρ,hw,ht,hc⟩ :=
    choose_section (σ:=τ) (π:=(alternatingGroup Label).subtype) hk hL hi hq' hp
      (fun g i => (α g).commutes (q i))
  letI : Algebra K N := ((algebraMap L N).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  letI := Finite.of_equiv A7 α.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  letI : FiniteDimensional L N := finite_of_finrank_pos (by rw [hd];decide)
  letI := FiniteDimensional.trans K L N
  obtain ⟨γ,hg,hγ⟩ := Motions.lift_action α ρ hρ
  obtain ⟨π,hπ⟩ := diagonal_action α γ hg
  exact ⟨N,_,_,_,_,inferInstance,inferInstance,_,π,w,(diagonal_degree α γ hg).trans hd,hd,
    diagonal_meet α γ hg,diagonal_generate α γ hg,galois_fixed _,
    fun g a => (hπ g _).trans (hg g a),fun g i => (hπ g _).trans ((hγ g _).trans (hw g i)),
    ht,hc,(cone_moments (k:=k) (m:=4) (r:=3) w).mp hc.ge,surface_nonzero hc,surface_ratios hc,
    fun _ _ h => surface_free hc h⟩

end Septic.CurveIndex
