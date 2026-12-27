import Septic.WedgeShift
import Septic.Triples
import Mathlib.Tactic.FinCases

/-! Записка 41, §11. Среднее и центрирование семи сопряжённых.
Разложение поправки к трёхформе по всем заменам одной метки. -/
namespace Septic
open Function

variable {k M : Type} [Field k] [Field M] [Algebra k M]

noncomputable def meanSeven (y : Label → M) := (7 : M)⁻¹ * ∑ i, y i

noncomputable def centerSeven (y : Label → M) (i : Label) := y i - meanSeven y

theorem meanSeven_smul (k : Type) [Field k] [Algebra k M] (y : Label → M) :
    meanSeven y = (7 : k)⁻¹ • ∑ i, y i := by
  rw [meanSeven,Algebra.smul_def,map_inv₀]
  rw [map_ofNat]

variable [CharZero M]

theorem centerSeven_add (y : Label → M) (t : M) :
    centerSeven (fun i => y i + t) = centerSeven y := by
  funext i
  simp only [centerSeven,meanSeven,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,mul_add]
  rw [Nat.cast_ofNat,inv_mul_cancel_left₀ (by norm_num : (7 : M) ≠ 0)]
  abel

theorem centerSeven_idem (y : Label → M) :
    centerSeven (centerSeven y) = centerSeven y := by
  change centerSeven (fun i => y i - meanSeven y) = centerSeven y
  simp only [sub_eq_add_neg,centerSeven_add]

theorem centerSeven_sum (y : Label → M) : ∑ i, centerSeven y i = 0 := by
  simp only [centerSeven,meanSeven,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Label,Fintype.card_fin,nsmul_eq_mul]
  rw [Nat.cast_ofNat,mul_inv_cancel_left₀ (by norm_num : (7 : M) ≠ 0),sub_self]

omit [CharZero M] in
theorem meanSeven_slot (k : Type) [Field k] [Algebra k M]
    (y : Label → M) (u : Triple) (i : Fin 3) :
    wedge k (update (y ∘ u) i (meanSeven y)) =
      (7 : k)⁻¹ • ∑ l : Label, wedge k (y ∘ update (⇑u) i l) := by
  simp only [comp_update]
  change wedgeAlt k M 3 (update (y ∘ u) i (meanSeven y)) =
    (7 : k)⁻¹ • ∑ l : Label, wedgeAlt k M 3 (update (y ∘ u) i (y l))
  rw [meanSeven_smul k,AlternatingMap.map_update_smul,AlternatingMap.map_update_sum]

theorem centerSeven_wedge (ht : Algebra.trdeg k M = 3) (y : Label → M) (u : Triple) :
    wedge k (centerSeven y ∘ u) = wedge k (y ∘ u) -
      (7 : k)⁻¹ • ∑ i : Fin 3, ∑ l : Label, wedge k (y ∘ update (⇑u) i l) := by
  have hs (a b : Forms k M 3) : (7 : k)⁻¹ • (a+b) = (7 : k)⁻¹ • a + (7 : k)⁻¹ • b :=
    by
      rw [← IsScalarTower.algebraMap_smul M _ (a+b),smul_add,
        IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
  rw [Fin.sum_univ_three,hs,hs,← meanSeven_slot k y u 0,
    ← meanSeven_slot k y u 1,← meanSeven_slot k y u 2,← sub_sub,← sub_sub]
  have hv (v : Fin 3 → M) : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  rw [hv (centerSeven y ∘ u),hv (update _ 0 _),hv (update _ 1 _),hv (update _ 2 _)]
  conv_rhs => lhs; lhs; lhs; arg 2; rw [hv (y ∘ u)]
  exact wedge_center ht (y (u 0)) (y (u 1)) (y (u 2)) (meanSeven y)

end Septic
