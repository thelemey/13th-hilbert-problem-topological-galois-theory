import Septic.HasseGaussRestriction
import Septic.HasseResidueSubfield

/-! Записка 55. §6. Ограничение нормирования и отражение равенств вычетов при вложении полей. -/
namespace Septic.HasseWitt
open IsLocalRing IntermediateField
open scoped IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {W : ValuationSubring Ω} {V : ValuationSubring M} {j : Resid V →+* Resid W}

theorem restrict_local (M : Type) [Field M] [Algebra M Ω] (W : ValuationSubring Ω) :
    IsLocalHom (restrictInclusion M W) := by
  constructor
  intro u hu
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have he : algebraMap M Ω u.val * v.val = 1 := congrArg Subtype.val hv
  have hn : u.val ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at he
    exact zero_ne_one he
  have hi : u.val⁻¹ ∈ restrictPlace M W := by
    apply ValuationSubring.mem_comap.mpr
    rw [map_inv₀,← eq_inv_of_mul_eq_one_right he]
    exact v.property
  exact isUnit_iff_exists_inv.mpr ⟨⟨u.val⁻¹,hi⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem restrict_place (M : Type) [Field M] [Algebra M Ω] (W : ValuationSubring Ω) :
    ∃ (V : ValuationSubring M) (j : Resid V →+* Resid W), ExtendsPlace V W j := by
  letI := restrict_local M W
  exact ⟨restrictPlace M W,ResidueField.map (restrictInclusion M W),
    fun u => ⟨restrictInclusion M W u,rfl,rfl⟩⟩

theorem ExtendsPlace.preimage (h : ExtendsPlace V W j) {x : M} {b : Resid W}
    (hx : Reduces W (algebraMap M Ω x) b) : ∃ a : Resid V, Reduces V x a ∧ j a = b := by
  let z : V := ⟨x,h.reflect hx⟩
  exact ⟨residue V z,⟨z,rfl,rfl⟩,(h z).unique hx⟩

theorem ExtendsPlace.descend (h : ExtendsPlace V W j) {x : M} {a : Resid V}
    (hx : Reduces W (algebraMap M Ω x) (j a)) : Reduces V x a := by
  obtain ⟨b,hb,he⟩ := h.preimage hx
  exact j.injective he ▸ hb

theorem lift_subfield {k R S : Type} [Field k] [Field R] [Field S] [Algebra k S]
    (i : R →+* S) (h : ∀ a : k, ∃ b : R, i b = algebraMap k S a) :
    ∃ f : k →+* R, ∀ a, i (f a) = algebraMap k S a := by
  choose g hg using h
  let f : k →+* R := {
    toFun := g
    map_zero' := i.injective (by rw [hg,map_zero,map_zero])
    map_one' := i.injective (by rw [hg,map_one,map_one])
    map_add' := fun a b => i.injective (by rw [hg,map_add,map_add,hg,hg])
    map_mul' := fun a b => i.injective (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨f,hg⟩

end Septic.HasseWitt
