import Mathlib.Topology.Homotopy.Lifting

/-! Записка 62. §9. Листы конечного накрытия на односвязном пространстве логарифмов. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {p : Y → B} {f : C(A, B)}

abbrev Sheets (p : Y → B) (f : C(A, B)) :=
  {g : C(A, Y) // p ∘ g = f}

def sheetEval (p : Y → B) (f : C(A, B)) (a : A) (g : Sheets p f) :
    {y : Y // p y = f a} :=
  ⟨g.val a,congrFun g.property a⟩

theorem sheet_bijective [SimplyConnectedSpace A] [LocPathConnectedSpace A]
    (hp : IsCoveringMap p) (f : C(A, B)) (a : A) : Bijective (sheetEval p f a) := by
  constructor
  · intro g h he
    have hh : g.val a = h.val a := congrArg Subtype.val he
    apply Subtype.ext
    apply ContinuousMap.coe_injective
    exact hp.eq_of_comp_eq g.val.continuous h.val.continuous
      (g.property.trans h.property.symm) a hh
  intro y
  obtain ⟨g,⟨he,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts f a y.val y.property
  exact ⟨⟨g,hg⟩,Subtype.ext he⟩

theorem sheets_finite [SimplyConnectedSpace A] [LocPathConnectedSpace A]
    (hp : IsCoveringMap p) (f : C(A, B)) (a : A)
    (hf : Finite {y : Y // p y = f a}) : Finite (Sheets p f) :=
  Finite.of_injective _ (sheet_bijective hp f a).1

end Septic.QuarticMotion
