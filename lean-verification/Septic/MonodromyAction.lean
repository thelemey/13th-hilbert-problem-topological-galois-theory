import Septic.MonodromyPullback

/-! Записка 53. Действие на модуле Кэлера, функториальность и переход к относительным дифференциалам. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}

variable {Y Z : Type} [Field Y] [Field Z] [Algebra k Y] [Algebra k Z]

noncomputable def push (u : X →ₐ[k] Y) : Ω[X⁄k] →ₗ[k] Ω[Y⁄k] := by
  letI : Algebra X Y := u.toRingHom.toAlgebra
  letI : IsScalarTower k X Y := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  exact (KaehlerDifferential.map k k X Y).restrictScalars k

theorem push_pure (u : X →ₐ[k] Y) (a b : X) :
    push u (a • D k X b) = u a • D k Y (u b) := by
  letI : Algebra X Y := u.toRingHom.toAlgebra
  letI : IsScalarTower k X Y := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  change KaehlerDifferential.map k k X Y (a • D k X b) = _
  rw [map_smul,map_D,← IsScalarTower.algebraMap_smul Y a]
  rfl

theorem ext_pure {V : Type} [AddCommGroup V] [Module k V]
    {f g : Ω[X⁄k] →ₗ[k] V} (he : ∀ a b : X, f (a • D k X b) = g (a • D k X b)) :
    f = g := by
  apply LinearMap.ext
  intro ω
  have hw : ω ∈ Submodule.span X (Set.range (D k X)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : X, f (c • ω) = g (c • ω) by simpa only [one_smul] using this 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨b,rfl⟩ a
    exact he a b
  · simp
  · intro y z _ _ hy hz a
    rw [smul_add,map_add,map_add,hy,hz]
  · intro a z _ hz u
    rw [smul_smul,hz]

theorem push_comp (u : X →ₐ[k] Y) (v : Y →ₐ[k] Z) :
    (push v).comp (push u) = push (v.comp u) := by
  apply ext_pure
  intro a b
  rw [LinearMap.comp_apply,push_pure,push_pure,push_pure]
  rfl

theorem push_id : push (AlgHom.id k X) = LinearMap.id := by
  apply ext_pure
  intro a b
  rw [push_pure]
  rfl

theorem push_pull (d : Derivation k M M) (u : M →ₐ[k] X) (v : X →ₐ[k] Y) (s a : M) :
    push v (pull d u s a) = pull d (v.comp u) s a := push_pure v _ _

noncomputable def action (σ : X ≃ₐ[k] X) : Ω[X⁄k] ≃ₗ[k] Ω[X⁄k] :=
  LinearEquiv.ofLinear (push σ.toAlgHom) (push σ.symm.toAlgHom)
    (by rw [push_comp,show σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id k X from
      AlgHom.ext σ.apply_symm_apply,push_id])
    (by rw [push_comp,show σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id k X from
      AlgHom.ext σ.symm_apply_apply,push_id])

noncomputable def acts {Γ : Type} [Group Γ] (σ : Γ →* (X ≃ₐ[k] X)) :
    Γ →* (Ω[X⁄k] ≃ₗ[k] Ω[X⁄k]) where
  toFun g := action (σ g)
  map_one' := by
    rw [map_one]
    exact LinearEquiv.toLinearMap_injective push_id
  map_mul' := by
    intro g r
    rw [map_mul]
    exact LinearEquiv.toLinearMap_injective
      (push_comp (σ r).toAlgHom (σ g).toAlgHom).symm

end Septic.Monodromy
