import Septic.Simple
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Basic

/-! Записка 49, §7. Подгруппы, фиксирующие кручение
порядка 2ⁿ. Коммутатор двух элементов, фиксирующих один
уровень, фиксирует следующий при n ≥ 1. -/
namespace Septic.Deformation
variable {G A : Type*} [Group G] [AddCommGroup A]

structure Action (G A : Type*) [Group G] [AddCommGroup A] where
  act : G → A →+ A
  one : ∀ P, act 1 P = P
  mul : ∀ g h P, act (g*h) P = act g (act h P)

namespace Action
variable (a : Action G A)

theorem inv (g : G) (P : A) : a.act g (a.act g⁻¹ P) = P := by
  rw [← a.mul,mul_inv_cancel,a.one]

theorem inv' (g : G) (P : A) : a.act g⁻¹ (a.act g P) = P := by
  rw [← a.mul,inv_mul_cancel,a.one]

def level (n : ℕ) : Subgroup G where
  carrier := {g | ∀ P : A, (2^n : ℕ) • P = 0 → a.act g P = P}
  one_mem' := fun P _ => a.one P
  mul_mem' := by
    intro g h hg hh P hP
    rw [a.mul,hh P hP,hg P hP]
  inv_mem' := by
    intro g hg P hP
    exact (congrArg (a.act g⁻¹) (hg P hP)).symm.trans (a.inv' g P)

theorem normal (n : ℕ) : (a.level n).Normal := by
  constructor
  intro g hg h P hP
  rw [a.mul,a.mul,hg _ (by rw [← map_nsmul,hP,map_zero]),a.inv]

theorem antitone : Antitone a.level := by
  intro m n h g hg P hP
  apply hg
  rw [show n = n-m+m by omega,pow_add,mul_smul,hP,smul_zero]

theorem commute {n : ℕ} (hn : 1 ≤ n) {g h : G} (hg : g ∈ a.level n) (hh : h ∈ a.level n)
    (P : A) (hp : (2^(n+1) : ℕ) • P = 0) : a.act g (a.act h P) = a.act h (a.act g P) := by
  have he (s : G) (hs : s ∈ a.level n) (t : G) (ht : t ∈ a.level n) :
      a.act s (a.act t P - P) = a.act t P - P := by
    apply a.antitone hn hs
    rw [pow_one,smul_sub,← map_nsmul,ht (2 • P) (by rwa [← mul_smul,← pow_succ]),sub_self]
  have hl := he g hg h hh
  have hr := he h hh g hg
  rw [map_sub] at hl hr
  rw [sub_eq_iff_eq_add.mp hl,sub_eq_iff_eq_add.mp hr]
  abel

theorem commutator {n : ℕ} (hn : 1 ≤ n) {g h : G} (hg : g ∈ a.level n) (hh : h ∈ a.level n) :
    g*h*g⁻¹*h⁻¹ ∈ a.level (n+1) := by
  intro P hp
  rw [a.mul,a.mul,a.mul,a.commute hn hg hh _ (by rw [← map_nsmul,← map_nsmul,hp,map_zero,map_zero]),
    a.inv,a.inv]

end Action
end Septic.Deformation
