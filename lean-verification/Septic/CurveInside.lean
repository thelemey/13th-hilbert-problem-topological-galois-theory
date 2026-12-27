import Septic.IndexChange
import Septic.TowerStep

/-! Реализация промежуточного поля диагонали в общем поле Ω.
Сохраняются образующий, пересечение и порождение композита. -/
namespace Septic.Curve
open IntermediateField
open scoped IntermediateField

variable {E M T Ω : Type} [Field E] [Field M] [Field T] [Field Ω]
    [Algebra E T] [Algebra E Ω] [Algebra T Ω] [IsScalarTower E T Ω]

def inside (Ω : Type) [Field Ω] [Algebra E Ω] [Algebra T Ω] [IsScalarTower E T Ω]
    (R : IntermediateField E T) : IntermediateField E Ω :=
  R.map (IsScalarTower.toAlgHom E T Ω)

theorem inside_mem {R : IntermediateField E T} {x : T} :
    algebraMap T Ω x ∈ inside Ω R ↔ x ∈ R := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (algebraMap T Ω).injective he ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem inside_generator (Ω : Type) [Field Ω] [Algebra E Ω] [Algebra T Ω]
    [IsScalarTower E T Ω] {R : IntermediateField E T} {z : R} (h : E⟮z⟯ = ⊤) :
    inside Ω R = E⟮algebraMap T Ω (z : T)⟯ := by
  have he : R = E⟮(z : T)⟯ := by
    have hu := adjoin_map E {z} R.val
    rw [h,Set.image_singleton,← AlgHom.fieldRange_eq_map,fieldRange_val] at hu
    exact hu
  have hl := congrArg (IntermediateField.map (IsScalarTower.toAlgHom E T Ω)) he
  rw [adjoin_map,Set.image_singleton] at hl
  exact hl

variable [Algebra E M] [Algebra M T] [Algebra M Ω] [IsScalarTower M T Ω]
    {R : IntermediateField E T}

theorem inside_meet (h : MeetInBase E M R T) (x : M) (hx : algebraMap M Ω x ∈ inside Ω R) :
    x ∈ Set.range (algebraMap E M) := by
  rw [IsScalarTower.algebraMap_apply M T Ω,inside_mem] at hx
  exact h x ⟨⟨_,hx⟩,rfl⟩

omit [Algebra E M] in
theorem inside_generate (hg : adjoin R (Set.range (algebraMap M T)) = ⊤)
    {k : Type} [Field k] [Algebra k Ω] (U : IntermediateField k Ω)
    (hu : ∀ a ∈ inside Ω R, a ∈ U) (hv : ∀ b : M, algebraMap M Ω b ∈ U)
    (x : T) : algebraMap T Ω x ∈ U := by
  have hx : x ∈ adjoin R (Set.range (algebraMap M T)) := by rw [hg]; trivial
  refine adjoin_induction R (p := fun y _ => algebraMap T Ω y ∈ U) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b,rfl⟩
    rw [← IsScalarTower.algebraMap_apply M T Ω]
    exact hv b
  · intro r
    exact hu _ (inside_mem.mpr r.property)
  · intro a b _ _ ha hb
    rw [map_add]
    exact U.add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact U.inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact U.mul_mem ha hb

end Septic.Curve
