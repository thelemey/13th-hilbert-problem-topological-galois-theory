import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Записка 57. §4. Точный мультипликативный характер циклической группы в поле констант. -/
namespace Septic.Torus
open scoped Classical

structure RootCharacter (k : Type) [Field k] (p : ℕ) where
  val : ZMod p → k
  zero : val 0 = 1
  add : ∀ a b, val (a+b) = val a * val b
  inj : Function.Injective val

theorem root_character (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (p : ℕ) [NeZero p] : Nonempty (RootCharacter k p) := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  let e := (hz.isUnit_unit (NeZero.ne p)).zmodEquivZPowers
  let f (i : ZMod p) : k := (e i).toMul.val.val
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · unfold f
    rw [map_zero];rfl
  · intro a b
    unfold f
    rw [map_add];rfl
  intro a b h
  exact e.injective (Additive.toMul.injective (Subtype.ext (Units.ext h)))

namespace RootCharacter

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ} (χ : RootCharacter k p)

theorem nonzero (i : ZMod p) : χ.val i ≠ 0 := by
  have he := χ.add i (-i)
  rw [add_neg_cancel,χ.zero] at he
  exact left_ne_zero_of_mul_eq_one he.symm

def lift (Ω : Type) [Field Ω] [Algebra k Ω] : RootCharacter Ω p where
  val i := algebraMap k Ω (χ.val i)
  zero := by rw [χ.zero,map_one]
  add a b := by rw [χ.add,map_mul]
  inj := (algebraMap k Ω).injective.comp χ.inj

theorem pow_eq_one (i : ZMod p) : χ.val i ^ p = 1 := by
  have he (m : ℕ) : χ.val (m • i) = χ.val i ^ m := by
    induction m with
    | zero => rw [zero_smul,χ.zero,pow_zero]
    | succ n ih => rw [succ_nsmul,χ.add,ih,pow_succ]
  rw [← he,nsmul_eq_mul,ZMod.natCast_self,zero_mul,χ.zero]

end RootCharacter

end Septic.Torus
