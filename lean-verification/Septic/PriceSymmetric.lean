import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.Basic

/-! Записка 58. §3. Экспонента симметрической группы в произвольной степени. -/
namespace Septic.Price
open Finset Equiv
open scoped Classical
variable {n d : ℕ}

theorem cycle_divides (hd : 0 < d) (hn : d ≤ n) : d ∣ Monoid.exponent (Perm (Fin n)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let e : (ZMod d ⊕ Fin (n-d)) ≃ Fin n := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,ZMod.card,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hn])
  let g := e.permCongr (Equiv.sumCongr (Equiv.addRight (1 : ZMod d)) (Equiv.refl _))
  have hg (i : ZMod d) : g (e (.inl i)) = e (.inl (i+1)) := by simp [g]
  have hp (s : ℕ) : (g^s) (e (.inl 0)) = e (.inl s) := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ',Perm.mul_apply,ih,hg,Nat.cast_succ]
  have he := hp (Monoid.exponent (Perm (Fin n)))
  rw [Monoid.pow_exponent_eq_one,Perm.one_apply] at he
  exact (ZMod.natCast_eq_zero_iff _ _).mp (Sum.inl.inj (e.injective he.symm))

theorem symmetric_exponent (n : ℕ) :
    Monoid.exponent (Perm (Fin n)) = (Icc 1 n).lcm id := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd.mpr
    intro g
    rw [← Perm.lcm_cycleType,Multiset.lcm_dvd]
    intro i hi
    have hu := (Perm.le_card_support_of_mem_cycleType hi).trans (card_le_univ g.support)
    rw [Fintype.card_fin] at hu
    exact dvd_lcm (f:=id) (mem_Icc.mpr ⟨(show 1 ≤ 2 by decide).trans
      (Perm.two_le_of_mem_cycleType hi),hu⟩)
  apply Finset.lcm_dvd
  intro i hi
  exact cycle_divides (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

end Septic.Price
