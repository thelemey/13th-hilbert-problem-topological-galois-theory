import Septic.QuarticMotionJet
import Septic.IntegralCoordinates

/-! Записка 62. §5. Выбор общей минимальной величины приращения для десяти координат. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}

theorem first_order {ι : Type} {f : ι → M} {t : ι → k} [Fintype ι]
    (h : ∀ i, Reduces V (f i) (r (t i))) (hn : ∃ i, f i ≠ algebraMap k M (t i)) :
    ∃ (c : M) (d : ι → Resid V), c ≠ 0 ∧ (∀ i, Jet r c (f i) (t i) (d i)) ∧ ∃ i, d i ≠ 0 := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨c,d,hc,hd,he⟩ := integral_coordinates V (fun j => f j - algebraMap k M (t j))
    ⟨i,sub_ne_zero.mpr hi⟩
  exact ⟨c,d,hc,fun j => ⟨h j,hd j⟩,he⟩

theorem joint_order (hx : Function.Injective X) (hi : i ≠ j) (ht : t i = t j)
    (h : ∀ l, Reduces V (X l) (r (t l))) (hu : ∀ l, Reduces V (![U,W,Z] l) (r (p l))) :
    ∃ (c : M) (d : Label → Resid V) (b : Fin 3 → Resid V), c ≠ 0 ∧
      (∀ l, Jet r c (X l) (t l) (d l)) ∧ (∀ l, Jet r c (![U,W,Z] l) (p l) (b l)) ∧
      (d ≠ 0 ∨ b ≠ 0) := by
  let f := Sum.elim X ![U,W,Z]
  let g := Sum.elim t p
  have hh : ∀ l, Reduces V (f l) (r (g l)) := Sum.rec h hu
  have hn : ∃ l, f l ≠ algebraMap k M (g l) := by
    by_contra! he
    exact hx.ne hi ((he (.inl i)).trans ((congrArg (algebraMap k M) ht).trans (he (.inl j)).symm))
  obtain ⟨c,d,hc,hd,l,hl⟩ := first_order hh hn
  refine ⟨c,d ∘ Sum.inl,d ∘ Sum.inr,hc,fun l => hd (.inl l),fun l => hd (.inr l),?_⟩
  rcases l with l|l
  · exact Or.inl (fun he => hl (congrFun he l))
  exact Or.inr (fun he => hl (congrFun he l))

end Septic.QuarticMotion
