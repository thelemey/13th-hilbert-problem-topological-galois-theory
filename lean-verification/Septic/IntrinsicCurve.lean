import Septic.NoRationalCurve
import Septic.PureIntersection
import Septic.RuledTarget

/-! Записка 50. Поле кривой положительного рода в D(s₁,s₂) лежит в D. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed M]
    {C Y : IntermediateField k M} {p q : M}

theorem positive_simple (hp : Transcendental D p) (hc : Algebra.trdeg k C = 1)
    (hf : C.FG) (hg : 0 < gapGenus k C) (hl : C ≤ enlarge D p) : C ≤ D := by
  let F := (algebraicClosure D M).restrictScalars k
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure D M).isAlgClosed
  have ha : algebraicClosure F M = ⊥ := algebraicClosure.algebraicClosure_eq_bot D M
  have ht : Transcendental F p := hp.algebraicClosure
  have he : enlarge D p ≤ enlarge F p :=
    enlarge_le ((base_le (algebraicClosure D M)).trans (le_enlarge F p)) (mem_enlarge F p)
  exact (le_inf hl (positive_constant ht ha hc hf hg (hl.trans he))).trans
    (pure_intersection hp).le

theorem Ruled.contains (h : Ruled D Y) (hc : Algebra.trdeg k C = 1)
    (hf : C.FG) (hg : 0 < gapGenus k C) (hl : C ≤ Y) : C ≤ D := by
  obtain ⟨_,p,q,hi,rfl,_⟩ := h
  obtain ⟨hq,hp⟩ := independent_pair_iff.mp hi
  have hu : C ≤ enlarge (enlarge D q) p := by
    rw [enlarge_pair,Set.pair_comm q p]
    exact hl
  exact positive_simple hq hc hf hg
    (positive_simple (D := enlarge D q) hp hc hf hg hu)

theorem Ruled.unique (h : Ruled D Y) (h' : Ruled C Y)
    (hd : Algebra.trdeg k D = 1) (hf : D.FG) (hg : 0 < gapGenus k D)
    (hd' : Algebra.trdeg k C = 1) (hf' : C.FG) (hg' : 0 < gapGenus k C) : D = C :=
  le_antisymm (h'.contains hd hf hg h.1) (h.contains hd' hf' hg' h'.1)

end Septic.Descent
