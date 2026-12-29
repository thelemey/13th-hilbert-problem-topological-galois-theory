import Septic.ModelTorsion
import Septic.OrbitTrace

/-! Записка 49, §7. Поднятая перестановка переносит
вложения над константами. Точка порядка больше двух исключает
неопределённость знака. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {P : Points (model p) M}

theorem lift_transport (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    (σ : M ≃+* M) (hσ : ∀ x : F, ∃ y : F, σ (algebraMap F M x) = algebraMap F M y)
    (e : Points (model p) M ≃+ Points (model p) M)
    (he : ∀ P, axis (e P) = (axis P).map σ)
    (ht : ∀ P, TwoPrimary P → e P = P) (τ : M →ₐ[F] M) :
    ∃ μ : M →ₐ[F] M, ∀ P, Point.map τ (e P) = e (Point.map μ P) := by
  let μ : M →ₐ[F] M :=
    ⟨σ.symm.toRingHom.comp (τ.toRingHom.comp σ.toRingHom),fun x => by
      change σ.symm (τ (σ (algebraMap F M x))) = algebraMap F M x
      apply σ.injective
      rw [σ.apply_symm_apply]
      obtain ⟨y,hy⟩ := hσ x
      rw [hy,τ.commutes]⟩
  have hh (P) : Point.map τ (e P) = e (Point.map μ P) ∨
      Point.map τ (e P) = -e (Point.map μ P) := by
    apply (axis_fiber _ _).mp
    rw [axis_map,he,he,axis_map]
    cases axis P with
    | none => rfl
    | some x =>
      change some (τ (σ x)) = some (σ (σ.symm (τ (σ x))))
      rw [σ.apply_symm_apply]
  refine ⟨μ,?_⟩
  rcases uniform_sign ((Point.map τ).comp e.toAddMonoidHom)
      (e.toAddMonoidHom.comp (Point.map μ)) hh with ha|ha
  · exact ha
  obtain ⟨T,hT,hn⟩ := torsion_asymmetric (M := M) hp hp'
  have hu : Point.map τ (e T) = -e (Point.map μ T) := ha T
  have hc := hT.constant hd hf hp hp'
  rw [ht T hT,fixes hf hc,fixes hf hc,ht T hT] at hu
  exact (hn hu).elim

theorem fixed_shifts (hd : Algebra.trdeg F M = 1)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    (P : Points (model p) M) {V : WeierstrassCurve F} (Y : Points V M)
    (h : ∀ C, TwoPrimary C → ∃ σ : M →ₐ[F] M,
      Point.map σ P = P+C ∧ Point.map σ Y = Y) : ¬ Moves F Y := by
  intro hy
  have hh := finite_at hd hy P
  apply infinite_torsion (M := M) hp hp'
  apply (hh.image (fun Q => Q-P)).subset
  intro C hc
  obtain ⟨σ,hp',hy'⟩ := h C hc
  exact ⟨P+C,⟨σ,hy',hp'⟩,add_sub_cancel_left _ _⟩

end Septic.Deformation
