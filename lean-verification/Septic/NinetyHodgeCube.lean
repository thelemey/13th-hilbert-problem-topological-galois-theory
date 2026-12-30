import Septic.NinetyHodgeGenerators
import Septic.NinetyHodgeComplement

/-! Записка 52. §4. Третья внешняя степень в знакопеременных координатах гиперплоскости суммы нуль. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

abbrev Tensor (k : Type) := Label → Label → Label → k

/-- Стягивание с вектором из семи единиц равно нулю. -/
def cube (k : Type) [Field k] : Submodule k (Tensor k) where
  carrier := {f | Alt f ∧ ∀ a b, ∑ c, f a b c = 0}
  zero_mem' := by simp [Alt]
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,h'⟩
    refine ⟨⟨fun a b c => ?_,fun a b c => ?_⟩,fun a b => ?_⟩
    · simp only [Pi.add_apply,hf.1 a b c,hg.1 a b c,neg_add]
    · simp only [Pi.add_apply,hf.2 a b c,hg.2 a b c,neg_add]
    · simp [sum_add_distrib,h,h']
  smul_mem' := by
    rintro x f ⟨hf,h⟩
    refine ⟨⟨fun a b c => ?_,fun a b c => ?_⟩,fun a b => ?_⟩
    · simp only [Pi.smul_apply,hf.1 a b c,smul_neg]
    · simp only [Pi.smul_apply,hf.2 a b c,smul_neg]
    · simp [← mul_sum,h]

theorem coeff_mem [CharZero k] (s : k) (i : Row) : coeff s i ∈ cube k := by
  refine ⟨coeff_alt _ _,fun a b => ?_⟩
  have hh := congrArg (read s) (contraction_check i a b)
  simp only [read_add,show read s (0,0) = 0 by simp [read]] at hh
  simp [Label,coeff,Fin.sum_univ_succ] at hh ⊢
  linear_combination hh/14

/-- Ненормированная звезда на возрастающей тройке индексов. -/
def starAt (a b c : Label) : Tensor k →ₗ[k] k where
  toFun f :=
    let v := rest a b c
    (orient a b c : k) * (f v.1 v.2.1 v.2.2.1 - f v.1 v.2.1 v.2.2.2 +
      f v.1 v.2.2.1 v.2.2.2 - f v.2.1 v.2.2.1 v.2.2.2)
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' x f := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

def IsStar (f g : Tensor k) : Prop :=
  ∀ a b c, a < b → b < c → starAt a b c f = g a b c

theorem read_sub (s : k) (v w : Pair) : read s (v-w) = read s v - read s w := by
  rw [sub_eq_add_neg,read_add,read_neg,sub_eq_add_neg]

theorem star_coeff [CharZero k] (hs : s^2 = -7) (i : Row) :
    IsStar (coeff s i) (s • coeff s i) := by
  intro a b c hab hbc
  have hh := congrArg (read s) (star_check i a b c hab hbc)
  simp only [read_times hs,signedSum,read_add,read_sub,
    show read s (orient a b c,0) = (orient a b c : k) by simp [read],
    show read s (0,1) = s by simp [read]] at hh
  simp only [starAt,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,coeff]
  linear_combination hh/14

theorem IsStar.unique [CharZero k] {f g h : Tensor k} (hg : g ∈ cube k) (hh : h ∈ cube k)
    (hu : IsStar f g) (hv : IsStar f h) : g = h := by
  funext a b c
  exact Alt.compare hg.1 hh.1
    (fun _ _ _ hab hbc => (hu _ _ _ hab hbc).symm.trans (hv _ _ _ hab hbc)) a b c

end Hodge

end Septic.Ninety
