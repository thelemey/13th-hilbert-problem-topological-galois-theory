import Septic.PriceScalarEmbeddings
import Septic.PriceScalarCosets

/-! Записка 58. §4. Сравнение стабилизаторов при расширении базы. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}

def includeAut (h : F ≤ D) : (M ≃ₐ[D] M) →* (M ≃ₐ[F] M) where
  toFun σ := AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv)
    fun a => σ.commutes (⟨a.val,h a.property⟩ : D)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem include_range (h : F ≤ D) : (includeAut h).range = fix F D := by
  ext σ
  constructor
  · rintro ⟨τ,rfl⟩ a ha
    exact τ.commutes (⟨a,ha⟩ : D)
  intro hs
  have hh (a : D) : σ.toRingEquiv (algebraMap D M a) = algebraMap D M a :=
    hs _ a.property
  exact ⟨AlgEquiv.ofRingEquiv hh,rfl⟩

theorem fix_sup (D E : IntermediateField k M) : fix D (D ⊔ E) = fix D E := by
  ext σ
  constructor
  · intro h a ha
    exact h a ((show E ≤ D ⊔ E from le_sup_right) ha)
  intro h a ha
  rw [← degree_base] at ha
  change a ∈ adjoin D (E : Set M) at ha
  change σ a = a
  induction ha using adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap a => exact σ.commutes _
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,ha,hb]
  | inv a _ ha => rw [map_inv₀,ha]

theorem index_change (h : F ≤ D) [hn : (fix F D).Normal] (E : IntermediateField k M) :
    (fix D (D ⊔ E)).index ∣ (fix F E).index := by
  rw [fix_sup,show fix D E = (fix F E).comap (includeAut h) from rfl,
    Subgroup.index_comap,include_range]
  exact normal_index _ _

theorem normal_constants (F : IntermediateField k M) :
    (fix F (F ⊔ algebraicClosure k M)).Normal := by
  rw [fix_sup]
  constructor
  intro σ h τ a ha
  have hτ : τ⁻¹ a ∈ algebraicClosure k M :=
    (map_mem_algebraicClosure_iff ((τ⁻¹).restrictScalars k).toAlgHom).mpr ha
  change τ (σ (τ⁻¹ a)) = a
  rw [show σ (τ⁻¹ a) = _ from h _ hτ]
  exact τ.apply_symm_apply _

end Scalar

end Septic.Price
