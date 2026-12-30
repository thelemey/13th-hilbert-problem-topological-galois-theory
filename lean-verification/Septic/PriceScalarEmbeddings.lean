import Septic.CostEmbeddings
import Septic.PriceEquivariantValues

/-! Записка 58. §4. Степень как индекс в группе автоморфизмов произвольного алгебраически замкнутого надполя. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}

theorem extend_embedding [IsAlgClosed M] [FiniteDimensional k E] (t : E →ₐ[k] M) :
    ∃ σ : M ≃ₐ[k] M, ∀ b : E, σ b.val = t b := by
  let C := algebraicClosure k M
  letI : IsAlgClosed C := (IsAlgClosed.algebraicClosure_eq_bot_iff C M).mp
    (algebraicClosure.algebraicClosure_eq_bot k M)
  letI : IsAlgClosure k C := ⟨inferInstance,inferInstance⟩
  have ha (u : E →ₐ[k] M) (b : E) : u b ∈ C :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic (R:=k) b).algHom u)
  let h : E ≤ C := fun a ha' => ha E.val ⟨a,ha'⟩
  letI : Algebra E C := (inclusion h).toAlgebra
  letI : IsScalarTower k E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let s : E →ₐ[k] C := t.codRestrict C.toSubalgebra (ha t)
  let σ := AlgEquiv.ofBijective (s.liftNormal C) (AlgHom.normal_bijective k C C _)
  obtain ⟨τ,hτ⟩ := extend_ambient (M:=M) σ.toRingEquiv
  have hc (a : k) : τ (algebraMap k M a) = algebraMap k M a := by
    conv_lhs => rw [IsScalarTower.algebraMap_apply k C M,hτ]
    exact congrArg (algebraMap C M) (σ.commutes a)
  refine ⟨AlgEquiv.ofRingEquiv hc,fun b => ?_⟩
  exact (hτ (algebraMap E C b)).trans (congrArg (algebraMap C M)
    (s.liftNormal_commutes C b))

def fix (F E : IntermediateField k M) : Subgroup (M ≃ₐ[F] M) where
  carrier := {σ | ∀ a ∈ E, σ a = a}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {σ _τ} h g a ha => (congrArg σ (g a ha)).trans (h a ha)
  inv_mem' := fun {σ} h a ha => σ.injective ((σ.apply_symm_apply a).trans (h a ha).symm)

theorem fix_index [CharZero M] [IsAlgClosed M] (he : F ≤ E)
    (hp : 0 < extensionDegree F E) : (fix F E).index = extensionDegree F E := by
  rw [degree_eq he] at hp ⊢
  let L := extendScalars he
  letI : FiniteDimensional F L := finite_of_finrank_pos hp
  let ρ := MonoidHom.id (M ≃ₐ[F] M)
  letI := onEmbeddings ρ L
  have hs : MulAction.stabilizer (M ≃ₐ[F] M) L.val = fix F E := by
    ext σ
    change σ.toAlgHom.comp L.val = L.val ↔ ∀ a ∈ E, σ a = a
    exact ⟨fun h a ha => DFunLike.congr_fun h ⟨a,ha⟩,fun h => AlgHom.ext fun a =>
      h _ a.property⟩
  have ho : MulAction.orbit (M ≃ₐ[F] M) L.val = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨σ,hσ⟩ := extend_embedding t
    exact ⟨σ,AlgHom.ext hσ⟩
  rw [← hs,MulAction.index_stabilizer,ho,Set.ncard_univ,Nat.card_eq_fintype_card,AlgHom.card]

end Scalar

end Septic.Price
