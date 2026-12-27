import Septic.FourObstruction
import Septic.ResidueCross

/-! Записка 45, §§7–8. На гамильтоновой конфигурации невозможно
отмеченное разбиение 3+3 с трансцендентными двойными отношениями
редуцированных меток. -/
namespace Septic
open Finset
variable {k M : Type} [Field k] [CharZero k] [Field M] [CharZero M]
    {p q s : M} {x t y : Label → M} {V : ValuationSubring M}
    [CharZero (Resid V)] [Algebra k (Resid V)]
    {u : Label → Resid V} {r : Resid V}

theorem balanced_exclusion (h : BranchFiber y t p q s)
    (hx : Hamilton x) (hx' : ∃ i, x i ≠ 0) (he : ProjectivePair x y)
    (ht : ∀ i, Reduces V (t i) (u i)) (hi : Function.Injective u) (hf : FreeCross k u)
    {A : Finset Label} (ha : A.card = 3) {i : Label} (hm : i ∉ A)
    (hp : Reduces V p (u i)) (hq : Reduces V q (u i)) (hr : r ≠ 0)
    (hw : ∀ j, Reduces V (y j*(t j-q)) (r*signedValue A u (u i) j)) : False := by
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < A.card)
  have hn := hi.ne (show j ≠ i by rintro rfl; exact hm hj)
  exact no_balanced_limits hf hi ha hm
    (balanced_chart hj hn hp hq hr ht hi hw h hx hx' he)

end Septic
