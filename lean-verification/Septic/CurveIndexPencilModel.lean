import Septic.CurveIndexPencilDouble
import Septic.CurveIndexPencilLabels
import Septic.NinetyExtension

/-! Записка 04. §4. Поле всех корней нормированного пучка. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}

structure PencilModel (k : Type) [Field k] [Algebra k M] (j : ℕ) (s : M) (z : Label → M) : Prop where
  shape : j = 1 ∨ j = 2
  trans : Transcendental k s
  roots : sevenPolynomial z = pencil j s
  gen : adjoin k (Set.range z) = ⊤

theorem not_critical (hj : j = 1 ∨ j = 2) (ht : Transcendental k s) :
    s ≠ criticalParameter j M := by
  intro he
  have hh : s = algebraMap k M (criticalParameter j k) := by
    rcases hj with rfl|rfl <;> simpa [criticalParameter,map_ofNat] using he
  exact ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) (criticalParameter j k))

variable (m : PencilModel k j s z)
include m

theorem PencilModel.inj [CharZero M] : Function.Injective z := by
  intro i l he
  by_contra hn
  have hm := pencil_simple (s:=s) m.shape (fun h => m.trans (h.symm ▸ isAlgebraic_zero))
    (not_critical m.shape m.trans) (pencil_at m.roots l)
  have hc : 1 < (univ.filter fun q => z q = z l).card :=
    one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,l,mem_filter.mpr ⟨mem_univ _,rfl⟩,hn⟩
  rw [fiber_card,m.roots,hm] at hc
  exact lt_irrefl _ hc

theorem PencilModel.splitting : IsSplittingField k⟮s⟯ M (overParameter k j s) := by
  have hj : j < 7 := by rcases m.shape with rfl|rfl <;> decide
  have he : (overParameter k j s).map (algebraMap k⟮s⟯ M) = sevenPolynomial z := by
    rw [overParameter,pencil_map,m.roots]
    rfl
  have hr : (overParameter k j s).rootSet M = Set.range z := by
    ext x
    rw [mem_rootSet_of_ne (show overParameter k j s ≠ 0 from (pencil_monic hj _).ne_zero),
      ← eval_map_algebraMap,he,m.roots,pencil_eval,sub_eq_zero]
    exact (pencil_labels m.roots x).symm
  rw [isSplittingField_iff_intermediateField,hr]
  refine ⟨?_,Ninety.generated m.gen⟩
  apply (splits_id_iff_splits _).mp
  rw [he,sevenPolynomial,pointsPolynomial]
  exact splits_prod _ fun i _ => splits_X_sub_C _

theorem PencilModel.fields [CharZero k] :
    CurveField k M ∧ IsGalois k⟮s⟯ M ∧ FiniteDimensional k⟮s⟯ M := by
  letI := m.splitting
  letI := IsSplittingField.finiteDimensional M (overParameter k j s)
  letI : Normal k⟮s⟯ M := Normal.of_isSplittingField (overParameter k j s)
  letI : IsGalois k⟮s⟯ M := ⟨⟩
  refine ⟨⟨?_,?_⟩,inferInstance,inferInstance⟩
  · rw [← m.gen]
    exact fg_adjoin_of_finite (Set.finite_range _)
  rw [trdeg_step_external m.trans,trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic k⟮s⟯ M),
    add_zero]

end Septic.CurveIndex
