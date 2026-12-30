import Septic.NinetyRecoverSection
import Septic.NinetyPrescribed

/-! Записка 52. §8. При спуске по группе сохраняются восстановление функции и порождение семью метками. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}
variable {B : Type} [Field B] [Algebra k B] [Algebra B P] [IsScalarTower k B P]

def WithRecovery (K : IntermediateField k Ω) (q : B) (l : k) (α : A7 ≃* (P ≃ₐ[B] P)) : Prop :=
    ∃ (N : Type) (_ : Field N) (_ : Algebra P N) (_ : Algebra B N)
      (_ : IsScalarTower B P N) (_ : Algebra k N) (_ : IsScalarTower k B N)
      (_ : IsScalarTower k P N) (_ : FiniteDimensional P N) (j : N →ₐ[P] Ω)
      (R : IntermediateField B N) (θ : A7 ≃* (N ≃ₐ[R] N))
      (w : Label → N) (s : labelField k w),
      finrank B R = 90 ∧ finrank P N = 90 ∧ MeetInBase B P R N ∧
      adjoin R (Set.range (algebraMap P N)) = ⊤ ∧
      (∀ g a, θ g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      (∀ g i, θ g (w i) = w (g • i)) ∧ Model l s (labelIn k w) ∧
      adjoin P (Set.range w) = ⊤ ∧ Recovers K (algebraMap B P q) w ∧ Function.Injective j

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem prescribed_recovery [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    [IsGalois B P] [IsAlgClosed k] [CharZero k] [Algebra ℚ k]
    (α : A7 ≃* (P ≃ₐ[B] P)) {q : B} (hq : Transcendental k q)
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    {l : k} (hl : Parameter l) (hf : (⊤ : IntermediateField k P).FG) : WithRecovery K q l α := by
  letI : CharZero P := charZero_of_injective_algebraMap (algebraMap k P).injective
  let τ : A7 →* (P ≃ₐ[k] P) := {
    toFun g := (α g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  have hi : Function.Injective τ := fun _ _ he =>
    α.injective (AlgEquiv.ext (fun a => DFunLike.congr_fun he a))
  have ha := (transcendental_algebraMap_iff (R:=k) (algebraMap B P).injective).mpr hq
  have he (g : A7) : τ g (algebraMap B P q) = algebraMap B P q := (α g).commutes q
  obtain ⟨N,y,w,h,hr⟩ := recovering_section (K:=K) ha he hk hl hf hi
  obtain ⟨R,θ,hd,hn,hm,hg,_,hθ,hw⟩ := h.descent α (fun _ _ => rfl)
  obtain ⟨s,_,m⟩ := h.curve
  letI : FiniteDimensional P N := finite_of_finrank_pos (by rw [hn]; decide)
  letI : IsScalarTower k B N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k P N, IsScalarTower.algebraMap_apply B P N,
      ← IsScalarTower.algebraMap_apply k B P]
  let j : N →ₐ[P] Ω := IsAlgClosed.lift
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,j,R,θ,w,s,hd,hn,hm,hg,hθ,hw,m,h.gen,hr,j.injective⟩

end Septic.Ninety
