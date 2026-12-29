import Septic.LineProducts

/-! Записка 50. В роде один существуют функции с единственным полюсом порядков два и три в любой точке. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

variable [IsAlgClosed F] [CharZero M]

theorem one_gap (h : CurveField F M) (hg : 0 < gapGenus F M) (hv : CurvePlace F v) :
    IsGap F v 1 :=
  ⟨one_pos,fun ⟨_,hp⟩ => Pic.no_simple_pole h hg hv hp⟩

theorem two_three (h : CurveField F M) (hg : gapGenus F M = 1) (hv : CurvePlace F v) :
    ∃ x y : M, SinglePole F v 2 x ∧ SinglePole F v 3 y := by
  rw [h.genus_eq hv] at hg
  obtain ⟨a,ha⟩ := Set.ncard_eq_one.mp hg
  have hh : 1 ∈ {n | IsGap F v n} := one_gap h (by rw [h.genus_eq hv,hg];decide) hv
  rw [ha,Set.mem_singleton_iff] at hh
  subst a
  have hn (n : ℕ) (h : n ≠ 1) : ¬ IsGap F v n :=
    fun ht => h (Set.mem_singleton_iff.mp (ha ▸ (show n ∈ {n | IsGap F v n} from ht)))
  obtain ⟨x,hx⟩ := not_gap (hn 2 (by decide))
  obtain ⟨y,hy⟩ := not_gap (hn 3 (by decide))
  exact ⟨x,y,hx,hy⟩

omit [IsAlgClosed F] [CharZero M] in
theorem single_order_bound {n : ℕ} (h : SinglePole F v n x) (hw : CurvePlace F w) :
    poleOrder w x ≤ if w = v then n else 0 := by
  split_ifs with he
  · subst w
    simp [poleOrder,h.2.1]
  rw [pole_le_iff]
  simpa using h.2.2 w hw he

theorem six_dependence (h : CurveField F M) (hg : 0 < gapGenus F M) (hv : CurvePlace F v)
    {t : Fin 7 → M} (hp : ∀ i, ∃ n ≤ 6, SinglePole F v n (t i)) :
    ¬ LinearIndependent F t := by
  intro hi
  let D := fun w => if w = v then 6 else 0
  have hh := h.gap_dimension (D := D) (T := {1}) (S := {v}) hv (by simp)
    (by intro j hj;rw [mem_singleton.mp hj]; exact ⟨one_gap h hg hv,by simp [D]⟩)
    (fun w _ hw => if_neg (by simpa using hw)) hi (by
      intro w hw i
      obtain ⟨n,hn,hu⟩ := hp i
      apply (single_order_bound hu hw).trans
      unfold D
      split_ifs <;> omega)
  simp [D] at hh

end Septic.Descent
