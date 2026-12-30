import Septic.CurveIndexFiveRows

/-! Записка 04. §5. Полнота списка из пяти строк и усиление при r ≥ 13. -/
namespace Septic.CurveIndex
open Price
variable {m r g g₀ : ℕ} {es : List ℕ}

theorem compare_dimension {t : ℕ} (ht : 2 ≤ t) (hr : t ≤ r)
    (hu : 2*g ≤ castelFormula m r) : 2*g ≤ castelFormula m t := by
  rw [← castel_formula m (ht.trans hr)] at hu
  rw [← castel_formula m ht]
  exact hu.trans (castel_anti _ hr)

theorem signature_cases (hp : 0 < m) (hm : m < 90) (hr : 9 ≤ r)
    (hg : 2 ≤ g) (he : ∀ e ∈ es, e ∈ allowed) (hd : 2520 ∣ m * joinOrders es)
    (hf : RH 2520 g g₀ es) (hu : 2*g ≤ castelFormula m r) :
    g₀ = 0 ∧ (13 ≤ r → g ≤ 169) ∧ ∃ fs, fs.Perm es ∧ Rows m g fs := by
  have hx := compare_dimension (by decide : 2 ≤ 9) hr hu
  have hb := of_decide_eq_true (List.all_eq_true.mp upper_440 m (List.mem_range.mpr hm))
  have ho : ∀ e ∈ es, 2 ≤ e :=
    fun e h => (show ∀ x ∈ allowed, 2 ≤ x by decide) _ (he e h)
  obtain ⟨rfl,hl⟩ := genus_range (by decide : 0 < 2520) hg ho hf (by omega)
  obtain ⟨fs,hs,hperm⟩ := short_complete he hl
  have hv := List.all_eq_true.mp rows_check m (List.mem_range.mpr hm)
  rw [if_pos ⟨hp,multiple_six he hd⟩] at hv
  have hy := List.all_eq_true.mp hv fs hs
  simp only [rowCheck,decide_eq_true_eq,joinOrders_perm hperm,defects_perm _ hperm] at hy
  unfold RH at hf
  rw [show 2 + defects 2520 es - 5040 = 2*g by omega,show 2*g/2 = g by omega] at hy
  obtain ⟨hc,ht⟩ := hy hd (by omega) hx
  exact ⟨rfl,fun h => ht (compare_dimension (by decide : 2 ≤ 13) h hu),fs,hperm,hc⟩

end Septic.CurveIndex
