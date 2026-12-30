import Septic.QuarticMotionMixRing

/-! Записка 62. §7. Рациональная подстановка, регулярная в паре предельных точек. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField
variable {x' y' : M} {F : IntermediateField k M}

variable {I : Type} {s : I → M}

/-- Координатное кольцо в выбранной карте, расширенное всеми функциями
малого поля, конечными в данном месте. -/
noncomputable def chartRing (V : ValuationSubring M) (F : IntermediateField k M) (s : I → M) :=
  Subring.closure (Set.range s ∪ {x | x ∈ F ∧ x ∈ V})

/-- Знаменатель не обращается в нуль после специализации. -/
def RegularMix (V : ValuationSubring M) (F : IntermediateField k M) (s : I → M) (x : M) :=
  ∃ p ∈ chartRing V F s, ∃ d ∈ chartRing V F s,
    ∃ t, Reduces V d t ∧ t ≠ 0 ∧ x = p / d

theorem chart_le_mix (h : ∀ i, s i ∈ mixRing V c F) :
    chartRing V F s ≤ mixRing V c F := by
  apply Subring.closure_le.mpr
  rintro x (⟨i,rfl⟩|⟨hx,hv⟩)
  · exact h i
  exact mix_field hx hv c

theorem RegularMix.mem (hx : RegularMix V F s x) (h : ∀ i, s i ∈ mixRing V c F) :
    x ∈ mixRing V c F := by
  obtain ⟨p,hp,d,hd,_,ht,hn,rfl⟩ := hx
  rw [div_eq_mul_inv]
  exact mul_mem (chart_le_mix h hp) (mix_inv (chart_le_mix h hd) ht hn)

theorem RegularMix.finite (hx : RegularMix V F s x) (h : ∀ i, s i ∈ mixRing V c F) :
    x ∈ V := by
  obtain ⟨y,_,⟨⟨_,⟨a,rfl,_⟩,_⟩,_⟩⟩ := hx.mem h
  exact a.property

end Septic.QuarticMotion
