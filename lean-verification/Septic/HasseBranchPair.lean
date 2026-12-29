import Septic.HasseBranchLeaf

/-! Записка 55. §4. Подъём двойного корня и порядок разности сопряжённых рядов. -/
namespace Septic.HasseWitt
open Finset Frobenius
open Polynomial hiding constantCoeff
open scoped Classical PowerSeries
variable {k : Type} [Field k] {a b : k}

namespace Branch
open PowerSeries (constantCoeff rescale)
local notation "Z" => PowerSeries.X
local notation "η" => PowerSeries.C
variable {Q : k[X]}
set_option maxHeartbeats 600000

variable [CharP k 17] [IsAlgClosed k]

theorem initial_slope (hq : Q.eval b ≠ 0) (ht : ft a b ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ((transform a b Q).map constantCoeff).IsRoot c ∧
      ((transform a b Q).map constantCoeff).derivative.eval c ≠ 0 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(ft a b) / Q.eval b) (by decide : 0 < 2)
  have he := (eq_div_iff hq).mp hc
  have hn : c ≠ 0 := by rintro rfl;simp [ht] at he
  refine ⟨c,hn,?_,?_⟩
  · rw [IsRoot,transform_reduction,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C,he,neg_add_cancel]
  rw [transform_reduction]
  simp [derivative_mul,derivative_pow,hq,two_unit k,hn]

omit [IsAlgClosed k] in
theorem difference (b : k) (v : k⟦X⟧) (hv : constantCoeff v ≠ 0) :
    ∃ u, IsUnit u ∧ rescale (-1:k) (η b+Z*v) - (η b+Z*v) = Z*u := by
  refine ⟨-rescale (-1:k) v - v,?_,?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_sub,map_neg,rescale_constant,
      sub_ne_zero]
    intro he
    exact hv ((mul_eq_zero.mp (show (2:k)*constantCoeff v = 0 by
      rw [two_mul];exact neg_eq_iff_add_eq_zero.mp he)).resolve_left (two_unit k))
  rw [map_add,map_mul,rescale_C,PowerSeries.rescale_neg_one_X]
  ring

theorem conjugate_pair (hm : (family a).rootMultiplicity b = 2) (ht : ft a b ≠ 0) :
    ∃ y, Solves a y ∧ constantCoeff y = b ∧
      ∃ u, IsUnit u ∧ rescale (-1:k) y - y = Z*u := by
  obtain ⟨Q,hq,hn⟩ := (family a).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (monic_septic _ _ _).ne_zero b
  rw [hm] at hq
  have hu : Q.eval b ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  obtain ⟨c,hc,he,hd⟩ := initial_slope hu ht
  obtain ⟨v,hv,hr⟩ := lift_root _ c he hd
  refine ⟨η b+Z*v,?_,?_,difference b v (hr.symm ▸ hc)⟩
  · rw [Solves,transformed hq,hv,mul_zero]
  simp


end Branch

end Septic.HasseWitt
