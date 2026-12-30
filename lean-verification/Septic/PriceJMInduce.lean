import Septic.PriceJMAdjacent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Записка 58. §8. Явное индуцирование с A₇ и знаковая симметрия. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable (ρ : alternatingGroup (Fin 7) →* Module.End k V)

noncomputable def liftSign (a : ℤˣ) : Perm (Fin 7) := (sign_surjective (Fin 7) a).choose

theorem liftSign_eq (a : ℤˣ) : sign (liftSign a) = a :=
  (sign_surjective (Fin 7) a).choose_spec

noncomputable def factor (a : ℤˣ) (g : Perm (Fin 7)) : alternatingGroup (Fin 7) :=
  ⟨liftSign a * g * (liftSign (a*sign g))⁻¹,by
    rw [mem_alternatingGroup,map_mul,map_mul,map_inv,liftSign_eq,liftSign_eq,mul_inv_cancel]⟩

theorem factor_one (a : ℤˣ) : factor a 1 = 1 := by
  apply Subtype.ext
  change liftSign a * 1 * (liftSign (a*sign (1:Perm (Fin 7))))⁻¹ = 1
  rw [map_one,mul_one,mul_one,mul_inv_cancel]

theorem factor_mul (a : ℤˣ) (g h : Perm (Fin 7)) :
    factor a (g*h) = factor a g * factor (a*sign g) h := by
  apply Subtype.ext
  simp only [factor,Subgroup.coe_mul,map_mul,← mul_assoc,inv_mul_cancel_right]

noncomputable def induce : Perm (Fin 7) →* Module.End k (ℤˣ → V) where
  toFun g := {
    toFun := fun x a => ρ (factor a g) (x (a*sign g))
    map_add' := by intro x y;funext a;exact map_add _ _ _
    map_smul' := by intro r x;funext a;exact map_smul _ _ _ }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext a
    change ρ (factor a 1) (x (a*sign (1:Perm (Fin 7)))) = x a
    rw [map_one,mul_one,factor_one,map_one,Module.End.one_apply]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    funext a
    change ρ (factor a (g*h)) (x (a*sign (g*h))) =
      ρ (factor a g) (ρ (factor (a*sign g) h) (x (a*sign g*sign h)))
    rw [factor_mul,map_mul,map_mul,mul_assoc,Module.End.mul_apply]

noncomputable def parity : Module.End k (ℤˣ → V) where
  toFun := fun x a => if a = 1 then x a else -x a
  map_add' := by intro x y;funext a;by_cases ha : a = 1 <;> simp [ha,add_comm]
  map_smul' := by intro r x;funext a;by_cases ha : a = 1 <;> simp [ha]

theorem parity_apply (x : ℤˣ → V) (a : ℤˣ) :
    parity (k:=k) x a = if a = 1 then x a else -x a := rfl

theorem parity_inj : Function.Injective (parity (V:=V) (k:=k)) := by
  intro x y h
  funext a
  have he := congrFun h a
  by_cases ha : a = 1 <;> simpa [parity_apply,ha] using he

theorem induce_odd {i : ℕ} (hi : i < 6) (x : ℤˣ → V) :
    induce ρ (adj i) (parity (k:=k) x) = -parity (k:=k) (induce ρ (adj i) x) := by
  funext a
  change ρ (factor a (adj i)) (parity (k:=k) x (a*sign (adj i))) =
      -(parity (k:=k) (induce ρ (adj i) x) a)
  have he : induce ρ (adj i) x a = ρ (factor a (adj i)) (x (a*sign (adj i))) := rfl
  rw [parity_apply,parity_apply,he,sign_adj hi]
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp

theorem rank_induce [FiniteDimensional k V] :
    finrank k (ℤˣ → V) = 2 * finrank k V := by
  rw [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_units_int,smul_eq_mul]

end JM

end Septic.Price
