import Septic.CompressionStage
import Septic.DiagonalField
import Septic.AmbientAutomorphism

/-! Записка 52. Вложение полученной ступени в исходное надполе, пересечение и степень. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω N : Type} [Field k] [Field Ω] [Field N] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [Algebra K N] [Algebra L N] [IsScalarTower K L N]

abbrev imageBase (R : IntermediateField K N) (j : N →ₐ[L] Ω) : IntermediateField k Ω :=
  (R.map (j.restrictScalars K)).restrictScalars k

noncomputable def baseRank {B T : Type} [Field B] [Field T] [Algebra B T]
    (R : IntermediateField B T) : ℕ := finrank B R

theorem baseRank_map {B T W : Type} [Field B] [Field T] [Field W] [Algebra B T] [Algebra B W]
    (R : IntermediateField B T) (j : T →ₐ[B] W) :
    baseRank (R.map j) = baseRank R := (R.equivMap j).toLinearEquiv.finrank_eq.symm

theorem image_degree (R : IntermediateField K N) (j : N →ₐ[L] Ω) :
    K ≤ imageBase R j ∧ extensionDegree K (imageBase R j) = baseRank R := by
  refine ⟨base_le _,?_⟩
  rw [imageBase,degree_restrict]
  exact baseRank_map R (j.restrictScalars K)

theorem image_meet {R : IntermediateField K N} (j : N →ₐ[L] Ω)
    (h : MeetInBase K L R N) :
    imageBase R j ⊓ L.restrictScalars k = K := by
  refine le_antisymm ?_ (le_inf (image_degree R j).1 (base_le L))
  rintro x ⟨⟨a,ha,he⟩,hx⟩
  let b : L := ⟨x,hx⟩
  have hb : a = algebraMap L N b := j.injective ((show j a = x from he).trans (j.commutes b).symm)
  obtain ⟨c,hc⟩ := h b ⟨⟨a,ha⟩,hb⟩
  have hu : c.val = x := congrArg Subtype.val hc
  exact hu ▸ c.property

theorem image_inside {R : IntermediateField K N} (j : N →ₐ[L] Ω)
    (h : adjoin R (Set.range (algebraMap L N)) = ⊤) (x : N) :
    j x ∈ imageBase R j ⊔ L.restrictScalars k := by
  let D := imageBase R j ⊔ L.restrictScalars k
  have hx : x ∈ adjoin R (Set.range (algebraMap L N)) := by rw [h]; trivial
  refine adjoin_induction R (p:=fun y _ => j y ∈ D) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a,rfl⟩
    rw [j.commutes]
    exact (show L.restrictScalars k ≤ D from le_sup_right) a.property
  · intro a
    exact (show imageBase R j ≤ D from le_sup_left) ⟨_,a.property,rfl⟩
  · intro a b _ _ ha hb
    rw [map_add]
    exact D.add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact D.inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact D.mul_mem ha hb

end Septic.Ninety
