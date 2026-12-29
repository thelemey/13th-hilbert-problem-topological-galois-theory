import Septic.Triples
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! Записка 54. §6. Фактор по прямой констант и гиперплоскость с нулевой суммой. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

def augmentation (k : Type) [Field k] : Submodule k (Label → k) where
  carrier := {u | ∑ i, u i = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_setOf] at ha hb
    simp only [Set.mem_setOf,Pi.add_apply,sum_add_distrib,ha,hb,add_zero]
  smul_mem' c x hx := by
    simp only [Set.mem_setOf] at hx
    simp only [Set.mem_setOf,Pi.smul_apply,← smul_sum,hx,smul_zero]

abbrev U (k : Type) [Field k] := ↥(augmentation k)

theorem seven_unit (k : Type) [Field k] [CharP k 17] : (7:k) ≠ 0 := by
  change (↑(7:ℕ) : k) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff k 17]
  decide

noncomputable def center (k : Type) [Field k] [CharP k 17] : (Label → k) →ₗ[k] U k where
  toFun u := ⟨fun i => u i - (∑ j, u j) / 7, by
    change ∑ i, (u i - (∑ j, u j) / 7) = 0
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      mul_div_cancel₀ _ (seven_unit k),sub_self]⟩
  map_add' u v := by
    apply Subtype.ext
    funext i
    change (u i + v i) - (∑ j, (u j + v j)) / 7 =
      (u i - (∑ j, u j) / 7) + (v i - (∑ j, v j) / 7)
    rw [sum_add_distrib,add_div]
    abel
  map_smul' c u := by
    apply Subtype.ext
    funext i
    change c * u i - (∑ j, c * u j) / 7 = c * (u i - (∑ j, u j) / 7)
    rw [← mul_sum,mul_sub,mul_div_assoc]

theorem center_fix (u : U k) : center k u.val = u := by
  apply Subtype.ext
  funext i
  change u.val i - (∑ j, u.val j) / 7 = u.val i
  rw [show ∑ j, u.val j = 0 from u.property,zero_div,sub_zero]

theorem center_kernel : LinearMap.ker (center k) = k ∙ (1 : Label → k) := by
  ext u
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro hu
    refine ⟨(∑ j, u j) / 7,?_⟩
    funext i
    have hh := congrArg (fun w : U k => w.val i) hu
    change u i - (∑ j, u j) / 7 = 0 at hh
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact (sub_eq_zero.mp hh).symm
  rintro ⟨c,rfl⟩
  apply Subtype.ext
  funext i
  change c * 1 - (∑ _j : Label, c * 1) / 7 = 0
  rw [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (seven_unit k),sub_self]

noncomputable def quotientU (k : Type) [Field k] [CharP k 17] :
    ((Label → k) ⧸ k ∙ (1 : Label → k)) ≃ₗ[k] U k :=
  (Submodule.quotEquivOfEq _ _ center_kernel.symm).trans
    ((center k).quotKerEquivOfSurjective fun u => ⟨u.val,center_fix u⟩)

end Septic.Frobenius
