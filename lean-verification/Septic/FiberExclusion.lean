import Septic.FiberConstants

/-! Записка 45, §§7–8. Исключение типа 3+3 непосредственно из
перестановок семёрки и тривиальности нормирования на константах слоя. -/
namespace Septic
open IntermediateField
variable {k M : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field M] [CharZero M] [Algebra k M] {x t y : Label → M} {p q s : M}

theorem BranchFiber.exclude_balanced (h : BranchFiber y t p q s)
    (r : Realizes k y) (hi : Function.Injective y)
    (hx : Hamilton x) (hx' : ∃ i, x i ≠ 0) (he : ProjectivePair x y)
    {D : IntermediateField k M} {V : ValuationSubring M}
    (hd : ∀ a ∈ D, a ∈ V) (ht : ∀ i, t i ∈ D)
    {u : Label → Resid V} (hu : ∀ i, Reduces V (t i) (u i))
    {A : Finset Label} (ha : A.card = 3) {i : Label} (hm : i ∉ A)
    (hp : Reduces V p (u i)) (hq : Reduces V q (u i))
    {l : Resid V} (hl : l ≠ 0)
    (hw : ∀ j, Reduces V (y j*(t j-q)) (l*signedValue A u (u i) j)) : False := by
  obtain ⟨hu',_,hf⟩ := free_reduction hd ht h.inj (h.free r hi) hu
  letI : CharZero (Resid V) := residue_charZero (algebraMap k (Resid V))
  exact balanced_exclusion h hx hx' he hu hu' hf ha hm hp hq hl hw

end Septic
