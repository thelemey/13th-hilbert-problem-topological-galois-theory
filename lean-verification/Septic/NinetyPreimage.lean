import Septic.NinetyDiagonal

/-! Записка 52. Поднятие усреднённого сечения к диагонально инвариантной функции на произведении. -/
namespace Septic.Ninety
open Finset IntermediateField Module
open scoped Classical IntermediateField
variable {k M K N P G : Type} [Field k] [Field M] [Field K] [Field N] [Field P]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra K N] [Algebra k N]
    [Algebra P N] [IsScalarTower P K N] [IsScalarTower k P N]
    {l : k} {s : M} {B : Layers l s} {j : M →ₐ[k] N}
    [Group G] [Fintype G] {τ : G →* (P ≃ₐ[k] P)} {ρ : G →* (M ≃ₐ[k⟮s⟯] M)}
    {x : N}
variable {T : Type} [Field T] [Algebra k T] [Algebra P T] [IsScalarTower k P T]
    {i : M →ₐ[k] T} {f : T →ₐ[P] N}

theorem averaged_preimage (he : ∀ x, f (i x) = j x)
    (hx : x ∈ averagedSpace (K:=K) τ ρ B j) :
    ∃ t ∈ averagedSpace (K:=P) τ ρ B i, f t = x := by
  let V := averagedSpace (K:=P) τ ρ B i
  let F := (f.restrictScalars k).toLinearMap
  change x ∈ V.map F
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨a,y,hy,rfl⟩
  refine ⟨translated (K:=P) τ ρ i a y,Submodule.subset_span ⟨a,y,hy,rfl⟩,?_⟩
  change f _ = _
  unfold translated
  rw [map_sum]
  apply sum_congr rfl
  intro g _
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,he,f.commutes,
    ← IsScalarTower.algebraMap_apply P K N]
  rfl

omit [IsScalarTower k P N] [IsScalarTower P K N] [IsScalarTower k P T] in
theorem averaged_fixed {t : T} (ht : t ∈ averagedSpace (K:=P) τ ρ B i) (g : G)
    (γ : T ≃ₐ[k] T) (ha : ∀ a, γ (algebraMap P T a) = algebraMap P T (τ g a))
    (hb : ∀ b, γ (i b) = i (ρ g b)) : γ t = t :=
  averaged_diagonal ht g γ.toAlgHom (AlgHom.id k T) ha hb

end Septic.Ninety
