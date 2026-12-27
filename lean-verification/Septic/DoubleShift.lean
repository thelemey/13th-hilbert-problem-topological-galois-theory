import Septic.GenericShift

/-! Записка 43, лемма 3. После выбора первого сдвига для второго
исключаем конечное число констант для каждого произведения первой
семёрки. Доказательство не требует нормализации плоскости. -/
namespace Septic
open Filter Finset IntermediateField
open scoped IntermediateField

variable {ι κ k M : Type} [Field M]

theorem IndependentSquares.nonzero {x : ι → M} (h : IndependentSquares x)
    (s : Finset ι) : ∏ i ∈ s, x i ≠ 0 := by
  intro he
  rcases s.eq_empty_or_nonempty with h'|h'
  · simp [h'] at he
  exact h s h' (he.symm ▸ IsSquare.zero)

theorem IndependentSquares.join {x : ι → M} {y : κ → M} (h : IndependentSquares x)
    (hy : ∀ s : Finset ι, ∀ u : Finset κ, u.Nonempty →
      ¬ IsSquare ((∏ i ∈ s, x i)*(∏ j ∈ u, y j))) :
    IndependentSquares (Sum.elim x y) := by
  intro s hs
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  change ¬ IsSquare ((∏ i ∈ s.toLeft, x i)*(∏ j ∈ s.toRight, y j))
  rcases s.toRight.eq_empty_or_nonempty with he|he
  · rw [he,prod_empty,mul_one]
    apply h
    obtain ⟨i,hi⟩ := hs
    cases i with
    | inl i => exact ⟨i,mem_toLeft.mpr hi⟩
    | inr i => exact (notMem_empty i (he ▸ mem_toRight.mpr hi)).elim
  exact hy _ _ he

variable [Field k] [Algebra k M] [CharZero k] [CharZero M]
    {t : Label → M} {D : IntermediateField k M}
    (hfg : (⊤ : IntermediateField k M).FG) (ht : ∀ i, t i ∈ D)
    (r : Realizes k t) (hi : Function.Injective t)

include hfg ht r hi in
theorem double_shift {p q : M} (hp : Transcendental D p) (hq : Transcendental D q) :
    ∀ᶠ a : k in cofinite, ∀ᶠ b : k in cofinite,
      IndependentSquares (Sum.elim (fun i => t i - (p + algebraMap k M a))
        (fun i => t i - (q + algebraMap k M b))) := by
  filter_upwards [generic_independent hfg ht r hi hp] with a ha
  have he := eventually_all.mpr (fun s => generic_shift hfg ht r hi hq (ha.nonzero s))
  filter_upwards [he] with b hb
  exact ha.join hb

end Septic
