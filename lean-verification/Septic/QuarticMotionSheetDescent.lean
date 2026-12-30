import Septic.QuarticMotionSheetPeriod

/-! Записка 62. §9. Спуск всех листов по фактор-отображению после уничтожения монодромии. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {p : Y → B} {f : C(A, B)}

open Topology

def KillsShifts (f : C(A, B)) (d : A → A) (m : ℕ) :=
  ∀ a b, f a = f b → ∃ τ : A → A, Continuous τ ∧ Surjective τ ∧
    (∀ z, f (τ z) = f z) ∧ τ^[m] (d a) = d b

theorem descend_sheet [Finite (Sheets p f)] (g : Sheets p f) (hf : IsQuotientMap f)
    {d : A → A} (hd : Continuous d) (hm : KillsShifts f d (sheetPeriod p f)) :
    ∃ s : C(B, Y), ∀ a, s (f a) = g.val (d a) := by
  choose r hr using hf.surjective
  let s : B → Y := fun b => g.val (d (r b))
  have hs (a : A) : s (f a) = g.val (d a) := by
    obtain ⟨τ,hc,hu,ht,he⟩ := hm a (r (f a)) (hr _).symm
    exact (congrArg g.val he.symm).trans (sheet_period g hc hu ht _)
  have he : s ∘ f = g.val ∘ d := funext hs
  exact ⟨⟨s,hf.continuous_iff.mpr (he.symm ▸ g.val.continuous.comp hd)⟩,hs⟩

theorem descend_sheets [SimplyConnectedSpace A] [LocPathConnectedSpace A]
    [Finite (Sheets p f)] (hp : IsCoveringMap p) (hf : IsQuotientMap f)
    {d : A → A} (hd : Continuous d) (hm : KillsShifts f d (sheetPeriod p f))
    (q : B → B) (hq : ∀ a, f (d a) = q (f a)) :
    ∃ s : Sheets p f → C(B, Y), ∀ b : B, ∀ y : Y, p y = q b ↔ ∃! g, s g b = y := by
  choose s hs using fun g : Sheets p f => descend_sheet g hf hd hm
  refine ⟨s,fun b y => ?_⟩
  obtain ⟨a,rfl⟩ := hf.surjective b
  rw [← hq]
  have hb := sheet_bijective hp f (d a)
  constructor
  · intro hy
    obtain ⟨g,hg⟩ := hb.2 ⟨y,hy⟩
    refine ⟨g,(hs g a).trans (congrArg Subtype.val hg),fun l hl => hb.1 ?_⟩
    rw [hg]
    exact Subtype.ext ((hs l a).symm.trans hl)
  rintro ⟨g,rfl,_⟩
  rw [hs]
  exact congrFun g.property (d a)

end Septic.QuarticMotion
