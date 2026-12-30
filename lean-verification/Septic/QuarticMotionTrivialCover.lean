import Septic.QuarticMotionLogShift

/-! Записка 62. §9. Конечное накрытие произведения трёх проколотых дисков распадается после одной степенной замены. -/
namespace Septic.QuarticMotion
open Function Set Topology
open scoped Classical

theorem power_trivialization {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
    (hp : IsCoveringMap p) (hfin : ∀ z, Finite {y : Y // p y = z}) :
    ∃ (m : ℕ) (hm : 0 < m) (I : Type) (_ : Finite I) (s : I → C(punctured,Y)),
      ∀ z : punctured, ∀ y : Y, p y = diskPower hm z ↔ ∃! i, s i z = y := by
  obtain ⟨a,ha⟩ := log_nonempty
  letI := sheets_finite hp expThree ⟨a,ha⟩ (hfin _)
  have hm := sheet_period_pos p expThree
  obtain ⟨s,hs⟩ := descend_sheets hp exp_quotient (dilate hm).continuous
    (power_kills_shifts hm) (diskPower hm) (exp_dilate hm)
  exact ⟨_,hm,Sheets p expThree,inferInstance,s,hs⟩

end Septic.QuarticMotion
