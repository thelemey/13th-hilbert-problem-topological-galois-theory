import Septic.WildPowers

/-! Записка 56. §3. Нижнее поле конечного чисто несепарабельного расширения совпадает с полем степеней. -/
namespace Septic.Wild
open Finset Module Frobenius Polynomial IntermediateField Descent
open scoped Classical WithZero IntermediateField
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [CharP L 17] [IsAlgClosed k]
    (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [CharP K 17] [FiniteDimensional K L] [IsPurelyInseparable K L]
include H

theorem level_eq {m : ℕ} (hr : finrank K L = 17^m) :
    level k L m = (inclusion k K L).fieldRange := by
  let j := inclusion k K L
  let e := AlgEquiv.ofInjective j j.injective
  have he : finrank K L = finrank j.fieldRange L :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl L) (by ext;rfl)
  letI : FiniteDimensional (level k L m) L :=
    FiniteDimensional.of_finrank_pos (by rw [level_rank H];positivity)
  apply IntermediateField.eq_of_le_of_finrank_le'
  · intro x hx
    obtain ⟨z,rfl⟩ := mem_level.mp hx
    exact power_down hr z
  exact le_of_eq ((level_rank H m).trans (hr.symm.trans he))

theorem pure_equiv {m : ℕ} (hr : finrank K L = 17^m) :
    ∃ e : L ≃+* K, ∀ x, algebraMap K L (e x) = x^(17^m) := by
  let j := inclusion k K L
  let f := iterateFrobenius L 17 m
  have hf (x : L) : f x ∈ j.fieldRange := by
    rw [← level_eq H hr]
    exact mem_level.mpr ⟨x,rfl⟩
  let g := f.codRestrict j.fieldRange.toSubalgebra.toSubring hf
  have hg : Function.Surjective g := by
    intro x
    have hu : x.val ∈ level k L m := (level_eq H hr).symm ▸ x.property
    obtain ⟨y,hy⟩ := mem_level.mp hu
    exact ⟨y,Subtype.ext hy⟩
  let u := RingEquiv.ofBijective g ⟨g.injective,hg⟩
  let e := AlgEquiv.ofInjective j j.injective
  refine ⟨u.trans e.symm.toRingEquiv,fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (u x))

end Septic.Wild
