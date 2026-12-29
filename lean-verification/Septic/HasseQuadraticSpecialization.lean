import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Записка 55. §6. Целочисленные соотношения для квадратного корня из 21 сохраняются при подстановке любого корня в характеристике 17. -/
namespace Septic.HasseWitt
open Polynomial
variable {K : Type} [Field K] [CharZero K] {r : K} (hr : r^2 = 21)

theorem nonsquare21 : ¬ IsSquare (21:ℚ) := by
  rw [Rat.isSquare_ofNat_iff]
  rintro ⟨n,hn⟩
  rcases Nat.lt_or_ge n 5 with h|h
  · have hh := Nat.mul_le_mul (show n ≤ 4 by omega) (show n ≤ 4 by omega)
    omega
  have hh := Nat.mul_le_mul h h
  omega

include hr

theorem root_irrational (a : ℚ) : (a:K) ≠ r := by
  intro ha
  have he : a^2 = 21 := by
    apply (algebraMap ℚ K).injective
    rw [map_pow,map_ofNat]
    change (a:K)^2 = 21
    rwa [ha]
  exact nonsquare21 ⟨a,by rw [← sq,he]⟩

theorem root_relation {a b : ℤ} (he : (a:K)+b*r = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    have hh : (b:K) ≠ 0 := Int.cast_ne_zero.mpr hn
    apply root_irrational hr (-(a:ℚ)/b)
    push_cast
    apply (div_eq_iff hh).mpr
    linear_combination -he
  rw [hb,Int.cast_zero,zero_mul,add_zero] at he
  exact ⟨Int.cast_eq_zero.mp he,hb⟩

omit [CharZero K] in
theorem polynomial_relation {k : Type} [Field k] {s : k} (hs : s^2 = 21) (p : ℤ[X]) :
    ∃ a b : ℤ, aeval r p = (a:K)+b*r ∧ aeval s p = (a:k)+b*s := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨a,0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha,hb⟩ := hp
    obtain ⟨c,d,hc,hd⟩ := hq
    refine ⟨a+c,b+d,?_,?_⟩
    · rw [map_add,ha,hc,Int.cast_add,Int.cast_add];ring
    rw [map_add,hb,hd,Int.cast_add,Int.cast_add];ring
  | monomial n c ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨21*b,a,?_,?_⟩
    · rw [pow_succ,← mul_assoc,map_mul,aeval_X,ha,Int.cast_mul,Int.cast_ofNat]
      linear_combination (b:K)*hr
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,hb,Int.cast_mul,Int.cast_ofNat]
    linear_combination (b:k)*hs

theorem specialize_relation {k : Type} [Field k] {s : k} (hs : s^2 = 21)
    (p : ℤ[X]) (hp : aeval r p = 0) : aeval s p = 0 := by
  obtain ⟨a,b,hp',he⟩ := polynomial_relation hr hs p
  obtain ⟨rfl,rfl⟩ := root_relation hr (hp'.symm.trans hp)
  simp [he]

end Septic.HasseWitt
