import Septic.FiniteFiber
import Septic.FiberConstants

/-! Записка 45. Выбор центра инверсии вне вычетов конечного
набора точек. Центр лежит в поле констант слоя. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {a l : M}

theorem constant_unit (hd : ∀ a ∈ D, a ∈ v.valuationSubring) (ha : a ∈ D) (hn : a ≠ 0) :
    v a = 1 := by
  obtain ⟨φ,hφ⟩ := residue_embedding hd
  apply (hφ ⟨a,ha⟩).val_eq
  intro he
  exact hn (congrArg Subtype.val (φ.injective (he.trans (map_zero φ).symm)))

theorem constant_sep (hd : ∀ a ∈ D, a ∈ v.valuationSubring) (ht : ∀ i, t i ∈ D)
    (hi : Function.Injective t) : SeparatedValues v t :=
  fun i j hij => constant_unit hd (D.sub_mem (ht i) (ht j)) (sub_ne_zero.mpr (hi.ne hij))

theorem chart_center [CharZero k] (hd : ∀ a ∈ D, a ∈ v.valuationSubring)
    (S : Finset M) : ∃ l ∈ D, ∀ a ∈ S, 1 ≤ v (a-l) := by
  classical
  have he (a : M) : ∃ b : D, ∀ c : D, c ≠ b → 1 ≤ v (a-c.val) := by
    by_cases h : ∃ b : D, v (a-b.val) < 1
    · obtain ⟨b,hb⟩ := h
      refine ⟨b,fun c hc => le_of_not_gt fun hh => ?_⟩
      have hh' := (v.map_sub (a-b.val) (a-c.val)).trans_lt (max_lt hb hh)
      rw [sub_sub_sub_cancel_left,constant_unit hd (D.sub_mem c.property b.property)
        (sub_ne_zero.mpr (mt Subtype.ext hc))] at hh'
      exact lt_irrefl _ hh'
    · push Not at h
      exact ⟨0,fun c _ => h c⟩
  choose b hb using he
  letI : Infinite D := Infinite.of_injective _ ((algebraMap k D).injective.comp (Nat.cast_injective (R := k)))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (S.image b)
  exact ⟨c.val,c.property,fun a ha => hb a c (fun h => hc (h.symm ▸ mem_image_of_mem b ha))⟩

theorem chart_ne (h : 1 ≤ v (a-l)) : a-l ≠ 0 := by
  intro he
  rw [he,map_zero] at h
  exact not_le_of_gt zero_lt_one h

theorem center_order (hl : v l ≤ 1) (ha : 1 ≤ v (a-l)) :
    placeOrder v (a-l) = -(poleOrder v a : ℤ) := by
  have he := fiber_order v (p := a) hl
  have hh : placeOrder v (l-a) = placeOrder v (a-l) := by
    rw [placeOrder,v.map_sub_swap,placeOrder]
  have hn := mt (order_pos v (chart_ne ha)).mp (not_lt_of_ge ha)
  unfold fiberMult at he
  omega

end Septic
