import Septic.ProjectivePair
import Septic.IntegralCoordinates

/-! Записка 44, §6. После общей нормировки четырёх коэффициентов
уравнение графика сохраняется в поле вычетов. -/
namespace Septic
variable {M : Type} [Field M] {t x : Label → M}
    {V : ValuationSubring M} {u y : Label → Resid V}

theorem ProjectivePair.reduce (h : ProjectivePair t x) (ht : ∀ i, Reduces V (t i) (u i))
    {s : M} (hx : ∀ i, Reduces V (s*x i) (y i)) :
    WeakPair u y := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  let f : Fin 4 → M := ![s*a,s*b,c,d]
  have hn : ∃ i, f i ≠ 0 := by
    by_contra! h
    have hc : c = 0 := h 2
    have hz : d = 0 := h 3
    simp [hc,hz] at hd
  obtain ⟨r,w,_,hw,i,hi⟩ := integral_coordinates V f hn
  refine ⟨w 0,w 1,w 2,w 3,?_,fun j => ?_⟩
  · fin_cases i
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr hi))
  · have hl := (((hw 2).mul (ht j)).add (hw 3)).mul (hx j)
    have hr := ((hw 0).mul (ht j)).add (hw 1)
    have eq : (r*f 2*t j+r*f 3)*(s*x j) = r*f 0*t j+r*f 1 := by
      change (r*c*t j+r*d)*(s*x j) = r*(s*a)*t j+r*(s*b)
      linear_combination r*s*(he j)
    rw [eq] at hl
    exact hl.unique hr

end Septic
