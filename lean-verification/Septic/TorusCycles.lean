import Septic.Simple
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow

/-! Записка 57. §4. Независимые p-циклы на непересекающихся блоках в знакопеременной группе. -/
namespace Septic.Torus
open Equiv Finset
open scoped Classical
variable {n p m t : ℕ} [NeZero p]

abbrev Tracks (p m t : ℕ) := (Fin m × ZMod p) ⊕ Fin t
abbrev Shifts (p m : ℕ) := Multiplicative (Fin m → ZMod p)

variable (e : Fin n ≃ Tracks p m t)

def roll (b : Shifts p m) : Perm (Fin n) :=
  (e.trans (sumCongr (prodCongrRight (fun j => Equiv.addRight (b.toAdd j)))
    (Equiv.refl (Fin t)))).trans e.symm

omit [NeZero p] in
theorem roll_cycle (b : Shifts p m) (j : Fin m) (a : ZMod p) :
    roll e b (e.symm (.inl (j,a))) = e.symm (.inl (j,a+b.toAdd j)) := by
  simp [roll]

omit [NeZero p] in
theorem roll_tail (b : Shifts p m) (i : Fin t) :
    roll e b (e.symm (.inr i)) = e.symm (.inr i) := by
  simp [roll]

def rotations : Shifts p m →* Perm (Fin n) where
  toFun := roll e
  map_one' := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
    · rw [roll_cycle];simp
    exact roll_tail e 1 l
  map_mul' b c := by
    apply Equiv.ext
    intro i
    rw [Perm.mul_apply]
    obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
    · rw [roll_cycle,roll_cycle,roll_cycle]
      simp [add_comm,add_left_comm]
    rw [roll_tail,roll_tail,roll_tail]

theorem shifts_card (p m : ℕ) [NeZero p] : Nat.card (Shifts p m) = p^m := by
  rw [Nat.card_congr (Multiplicative.toAdd : Shifts p m ≃ (Fin m → ZMod p)),
    Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]

omit [NeZero p] in
theorem rotations_injective : Function.Injective (rotations e) := by
  intro b c h
  apply Multiplicative.toAdd.injective
  funext i
  have he : roll e b (e.symm (.inl (i,0))) = roll e c (e.symm (.inl (i,0))) :=
    DFunLike.congr_fun h _
  rw [roll_cycle,roll_cycle,e.symm.injective.eq_iff] at he
  simpa using he

theorem rotations_even (h : Odd p) (b : Shifts p m) : rotations e b ∈ alternatingGroup (Fin n) := by
  have hb : b ^ Nat.card (Shifts p m) = 1 := pow_card_eq_one'
  have hs := congrArg (Perm.sign.comp (rotations e)) hb
  rw [map_pow,map_one,shifts_card,MonoidHom.comp_apply] at hs
  apply Perm.mem_alternatingGroup.mpr
  rcases Int.units_eq_one_or (rotations e b).sign with h'|h'
  · exact h'
  have ho : Odd (p^m) := h.pow
  rw [h',ho.neg_one_pow] at hs
  exact False.elim ((by decide : (-1:ℤˣ) ≠ 1) hs)

def evenCycles (h : Odd p) : Shifts p m →* alternatingGroup (Fin n) :=
  (rotations e).codRestrict (alternatingGroup (Fin n)) (rotations_even e h)

theorem evenCycles_injective (h : Odd p) : Function.Injective (evenCycles e h) :=
  fun _ _ he => rotations_injective e (congrArg Subtype.val he)

end Septic.Torus
