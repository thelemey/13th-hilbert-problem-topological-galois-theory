import Septic.HasseGaussRestriction
import Septic.HasseResidueSubfield

/-! Записка 59. §§3–4. Вложение полей вычетов и точное продолжение нормирования. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra K Ω]
open HasseWitt IsLocalRing
variable {V : ValuationSubring Ω} {W : ValuationSubring K} {j : Resid W →+* Resid V}

theorem restrict_residue (K : Type) [Field K] [Algebra K Ω] (V : ValuationSubring Ω) :
    ∃ j : Resid (restrictPlace K V) →+* Resid V, ExtendsPlace (restrictPlace K V) V j := by
  let W := restrictPlace K V
  let q := (residue V).comp (restrictInclusion K V)
  have hk : RingHom.ker (residue W) ≤ RingHom.ker q := by
    intro a ha
    change residue W a = 0 at ha
    change residue V (restrictInclusion K V a) = 0
    by_contra hn
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp hn)
    have he : algebraMap K Ω a.val * b.val = 1 := congrArg Subtype.val hb
    have hh : a.val ≠ 0 := by
      intro hz
      rw [hz,map_zero,zero_mul] at he
      exact zero_ne_one he
    have hi : a.val⁻¹ ∈ W := by
      change algebraMap K Ω a.val⁻¹ ∈ V
      rw [map_inv₀,← eq_inv_of_mul_eq_one_right he]
      exact b.property
    exact (residue_ne_zero_iff_isUnit a).mpr
      (isUnit_iff_exists_inv.mpr ⟨⟨_,hi⟩,Subtype.ext (mul_inv_cancel₀ hh)⟩) ha
  let j := RingHom.liftOfSurjective (residue W) residue_surjective
    (⟨q,hk⟩ : {r // RingHom.ker (residue W) ≤ RingHom.ker r})
  refine ⟨j,fun a => ⟨restrictInclusion K V a,rfl,?_⟩⟩
  change q a = j (residue W a)
  simp [j,RingHom.liftOfRightInverse_comp_apply]

theorem restrict_eq (h : ExtendsPlace W V j) : restrictPlace K V = W := by
  ext a
  constructor
  · intro ha
    exact h.reflect (b:=residue V ⟨_,ha⟩) ⟨⟨_,ha⟩,rfl,rfl⟩
  intro ha
  obtain ⟨x,hx,_⟩ := h ⟨a,ha⟩
  change algebraMap K Ω a ∈ V
  exact hx ▸ x.property

theorem prolong (Ω : Type) [Field Ω] [Algebra K Ω] (W : ValuationSubring K) :
    ∃ V : ValuationSubring Ω, restrictPlace K V = W := by
  let g := (algebraMap K Ω).comp W.subtype
  have hi : Function.Injective g := (algebraMap K Ω).injective.comp Subtype.val_injective
  obtain ⟨V,j,_,hj⟩ := factor_place g hi (residue W) residue_surjective
  exact ⟨V,restrict_eq (j:=j) hj⟩

end Septic.Places
