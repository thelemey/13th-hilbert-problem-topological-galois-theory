import Septic.HasseBranchSeriesRoots

/-! Записка 55. §4. Полное расщепление септики над k[[z]] и квадратный локальный параметр. -/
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

variable {x : Label → k⟦X⟧}

theorem Simple.distinct (hx : Simple x) : Function.Injective x := by
  obtain ⟨u,hu,he⟩ := hx.vandermonde
  apply Matrix.det_vandermonde_ne_zero_iff.mp
  rw [he]
  exact mul_ne_zero PowerSeries.X_ne_zero hu.ne_zero

theorem product_criterion {R : Type} [CommRing R] [IsDomain R]
    (t : R) (y : Label → R) (hi : Function.Injective y) (hy : ∀ i, (poly t).eval (y i) = 0) :
    poly t = ∏ i, (X-C (y i)) := by
  symm
  let q := ∏ i, (X-C (y i))
  have hd : q.natDegree = 7 := by simp [q,Label]
  have hl : q.coeff 7 = 1 := by
    rw [← hd,coeff_natDegree]
    exact (monic_prod_X_sub_C y univ).leadingCoeff
  have hm : (poly t).natDegree = 7 := by unfold poly Diagram.septicOver;compute_degree!
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    rw [eval_sub,hy,sub_zero,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [Fintype.card_fin]
  refine Nat.lt_of_le_of_lt ?_ (by decide : 6 < 7)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub]
  by_cases he : n = 7
  · subst n
    change q.coeff 7 - _ = _
    rw [hl]
    simp [poly,Diagram.septicOver,coeff_X_pow,coeff_C_mul,coeff_one,-map_pow]
  change q.coeff n - _ = _
  rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : (poly t).natDegree < n),sub_zero]

theorem Simple.factor (hx : Simple x) (hp : ∀ i, Solves a (x i)) :
    poly (η a+Z^2) = ∏ i, (X-C (x i)) :=
  product_criterion _ _ hx.distinct hp

theorem Simple.parameter [CharP k 17] (hx : Simple x) :
    ∃ g, IsUnit g ∧ x 2 - x 1 = Z * ram k g := by
  obtain ⟨u,hu,he⟩ := hx.collision
  have hh : rescale (-1:k) (x 2 - x 1) = -(x 2 - x 1) := by
    rw [map_sub,hx.swap,hx.swap,Equiv.swap_apply_right,Equiv.swap_apply_left,neg_sub]
  obtain ⟨g,hg,_⟩ := odd_series hh
  have hg' := mul_left_cancel₀ PowerSeries.X_ne_zero (he.symm.trans hg)
  refine ⟨g,?_,hg⟩
  rw [hg',PowerSeries.isUnit_iff_constantCoeff,constant_ram] at hu
  exact PowerSeries.isUnit_iff_constantCoeff.mpr hu


end Branch

end Septic.HasseWitt
