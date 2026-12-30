import Septic.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Записка 57. §4. Группа квадрата на первых четырёх буквах с компенсацией знака на пятой и шестой. -/
namespace Septic.Torus
open Equiv DihedralGroup

def quarter : A7 :=
  ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5, by
    rw [Perm.mem_alternatingGroup,map_mul,map_mul,map_mul,Perm.sign_swap (by decide),
      Perm.sign_swap (by decide),Perm.sign_swap (by decide),Perm.sign_swap (by decide)]
    decide⟩

def flipSquare : A7 :=
  ⟨swap 1 3 * swap 4 5, by
    rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap (by decide),
      Perm.sign_swap (by decide),neg_mul_neg,one_mul]⟩

def square (g : DihedralGroup 4) : A7 :=
  match g with
  | r i => quarter ^ i.val
  | sr i => flipSquare * quarter ^ i.val

set_option maxHeartbeats 1600000 in
theorem square_mul (g h : DihedralGroup 4) : square (g*h) = square g * square h := by
  apply Subtype.ext
  apply Equiv.ext
  cases g with
  | r a | sr a =>
    cases h with
    | r b | sr b => revert a b; decide

def squareAction : DihedralGroup 4 →* A7 where
  toFun := square
  map_one' := by change quarter ^ 0 = 1;rw [pow_zero]
  map_mul' := square_mul

theorem square_inj : Function.Injective squareAction := by
  apply (injective_iff_map_eq_one _).mpr
  intro g h
  have ha : (square g).val 0 = 0 := congrArg (fun x : A7 => x.val 0) h
  have hb : (square g).val 1 = 1 := congrArg (fun x : A7 => x.val 1) h
  clear h
  cases g with
  | r a | sr a => revert a;decide

theorem two_sylow : ∃ P : Sylow 2 A7, Nonempty (DihedralGroup 4 ≃* P) := by
  have he : Nat.card squareAction.range = 2^3 :=
    (Nat.card_congr (MonoidHom.ofInjective square_inj).toEquiv.symm).trans nat_card
  have hd : ¬ 2 ∣ squareAction.range.index := by
    have hh := squareAction.range.card_mul_index
    rw [he,order_A7] at hh
    omega
  exact ⟨(IsPGroup.of_card he).toSylow hd,⟨MonoidHom.ofInjective square_inj⟩⟩

end Septic.Torus
