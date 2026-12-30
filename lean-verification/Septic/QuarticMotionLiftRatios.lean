import Septic.QuarticMotionJet
import Septic.QuarticMotionRatioVolume

/-! Записка 62. §6. Два независимых вычета отношений и ненулевой элемент с нулевым вычетом. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField
variable {I : Type} {z : I → M} {p : I → k} {b' : I → Resid V} {F : IntermediateField k M}

variable [Algebra k (Resid V)] [CharZero (Resid V)]

theorem lift_ratios (h : OverBase V (algebraMap k (Resid V))) (hm : ∀ i, z i ∈ F)
    (hj : ∀ i, Jet (algebraMap k (Resid V)) c (z i) (p i) (b' i))
    (hb : Big k b') :
    ∃ (w : Fin 2 → F) (s : Fin 2 → Resid V) (t : F), t ≠ 0 ∧
      Reduces V (t : M) 0 ∧ (∀ l, Reduces V (w l : M) (s l)) ∧ AlgebraicIndependent k s := by
  obtain ⟨i,j,l,hi,hu⟩ := hb.independent
  let d (m : I) : F := ⟨z m - algebraMap k M (p m),sub_mem (hm m) (F.algebraMap_mem _)⟩
  have hd (m : I) : Reduces V (c * (d m : M)) (b' m) := (hj m).slope
  have hc := (mul_ne_zero_iff.mp ((hd i).ne_zero hi)).1
  have hn : d i ≠ 0 := by
    intro he
    have hh := (mul_ne_zero_iff.mp ((hd i).ne_zero hi)).2
    exact hh (congrArg Subtype.val he)
  have hz : Reduces V (d i : M) 0 := by
    have hh := (hj i).value.sub (h (p i))
    rw [sub_self] at hh
    exact hh
  have hr (m : I) : Reduces V ((d m / d i : F) : M) (b' m / b' i) := by
    have hh := (hd m).div (hd i) hi
    rw [mul_div_mul_left _ _ hc] at hh
    exact hh
  refine ⟨![d j / d i,d l / d i],_,d i,hn,hz,?_,hu⟩
  intro m
  fin_cases m
  · exact hr j
  exact hr l

end Septic.QuarticMotion
