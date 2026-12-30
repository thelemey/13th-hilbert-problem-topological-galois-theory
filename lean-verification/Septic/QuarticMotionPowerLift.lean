import Septic.QuarticMotionTrivialCover

/-! Записка 62. §9. Подъём степенной карты через любую заданную точку слоя. -/
namespace Septic.QuarticMotion
open Function Set Topology
open scoped Classical

theorem power_lift {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
    (hp : IsCoveringMap p) (hfin : ∀ z, Finite {y : Y // p y = z}) :
    ∃ (m : ℕ) (hm : 0 < m), ∀ z : punctured, ∀ y : Y, p y = diskPower hm z →
      ∃ s : Sheets p (diskPower hm), s.val z = y := by
  obtain ⟨a,ha⟩ := log_nonempty
  letI := sheets_finite hp expThree ⟨a,ha⟩ (hfin _)
  have hm := sheet_period_pos p expThree
  refine ⟨_,hm,fun z y hy => ?_⟩
  obtain ⟨b,rfl⟩ := exp_onto z
  rw [← exp_dilate hm] at hy
  obtain ⟨g,hg⟩ := (sheet_bijective hp expThree (dilate hm b)).2 ⟨y,hy⟩
  obtain ⟨s,hs⟩ := descend_sheet g exp_quotient (dilate hm).continuous (power_kills_shifts hm)
  refine ⟨⟨s,?_⟩,(hs b).trans (congrArg Subtype.val hg)⟩
  funext u
  obtain ⟨c,rfl⟩ := exp_onto u
  rw [Function.comp_apply,hs,← exp_dilate hm]
  exact congrFun g.property (dilate hm c)

end Septic.QuarticMotion
