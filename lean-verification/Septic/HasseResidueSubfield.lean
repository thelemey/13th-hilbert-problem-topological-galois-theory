import Septic.HasseGaussField
import Septic.HasseResidueClosed

/-! Записка 55. §6. Вычеты констант как подполе в заданном поле вычетов. -/
namespace Septic.HasseWitt
open IsLocalRing
variable (K : Type) {M : Type} [Field K] [Field M] [Algebra K M] (V : ValuationSubring M)

def residueOf : Subfield (Resid V) where
  carrier := {b | ∃ a : K, Reduces V (algebraMap K M a) b}
  zero_mem' := ⟨0,by rw [map_zero];exact Reduces.zero V⟩
  one_mem' := ⟨1,by rw [map_one];exact Reduces.one V⟩
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,by rw [map_add];exact hc.add hd⟩
  mul_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,by rw [map_mul];exact hc.mul hd⟩
  neg_mem' := by
    rintro a ⟨c,hc⟩
    exact ⟨-c,by rw [map_neg];simpa only [zero_sub] using (Reduces.zero V).sub hc⟩
  inv_mem' := by
    rintro a ⟨c,hc⟩
    by_cases ha : a = 0
    · exact ⟨0,by rw [ha,inv_zero,map_zero];exact Reduces.zero V⟩
    exact ⟨c⁻¹,by rw [map_inv₀];exact hc.inv ha⟩

theorem residueOf.base : BaseResidue K (residueOf K V) V :=
  fun a b hb => ⟨⟨b,⟨a,hb⟩⟩,rfl⟩

theorem residueOf.lifts : BaseLifts K (residueOf K V) V := fun b => b.property

def restrictPlace := V.comap (algebraMap K M)

def restrictInclusion : restrictPlace K V →+* V :=
  ((algebraMap K M).comp (restrictPlace K V).subtype).codRestrict V.toSubring
    (fun x => x.property)

noncomputable def residueOf.reduce : restrictPlace K V →+* residueOf K V :=
  ((residue V).comp (restrictInclusion K V)).codRestrict (residueOf K V).toSubring
    (fun x => show ∃ a : K, Reduces V (algebraMap K M a) _ from
      ⟨x.val,restrictInclusion K V x,rfl,rfl⟩)

theorem residueOf.onto : Function.Surjective (residueOf.reduce K V) := by
  rintro ⟨b,a,x,hx,rfl⟩
  have ha : a ∈ restrictPlace K V := by
    change algebraMap K M a ∈ V
    rw [← hx]
    exact x.property
  refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
  exact congrArg (residue V) (show restrictInclusion K V ⟨a,ha⟩ = x from Subtype.ext hx.symm)

theorem residueOf.closed [IsAlgClosed K] : IsAlgClosed (residueOf K V) :=
  closed_of_valuation _ (residueOf.reduce K V) (residueOf.onto K V)

end Septic.HasseWitt
