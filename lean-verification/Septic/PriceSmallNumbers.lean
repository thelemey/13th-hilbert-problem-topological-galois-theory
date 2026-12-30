import Septic.PriceCycleOrders

/-! Записка 58. §§5–7, 9. Дополнительные целочисленные проверки скрипта verify_thresholds.py. -/
namespace Septic.Price


def centralSize (k : ℕ) := 2^k * k.factorial * (7-2*k).factorial

theorem small_checks :
    ((List.range 121).filter (fun s => decide (s ≠ 0 ∧ s ∣ 120 ∧ s%7 = 1))) = [1,8,15,120] ∧
    ((List.range 121).filter (fun h => decide (91 ≤ h ∧ h ∣ 720))) = [120] ∧
    [1,2,3].map centralSize = [240,48,48] ∧
    Nat.gcd 168 (joinOrders (orders 7 true)) = 84 := by decide +kernel

theorem short_orbits :
    (((orders 7 false).map fun e => 5040/e).filter fun s => s < 840).toFinset =
      {420,504,720} ∧
    ∀ x ∈ [6*72,7*84,7*96,7*108], x ∉ [420,504,720] := by decide +kernel

theorem sylow_counts {s : ℕ} (hs : s ∣ 120) (ho : s%7 = 1) :
    s ∈ [1,8,15,120] := by
  rw [← small_checks.1]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hs)),
    decide_eq_true ⟨(Nat.pos_of_dvd_of_pos hs (by decide)).ne',hs,ho⟩⟩

theorem small_six {b m : ℕ} (hb : b ∣ 720) (hm : 3 ≤ m) (hk : b ≤ 120)
    (ht : 30*m < b) (hd : b ∣ m*60) : False := by
  have hh : b ∈ [120] := by
    rw [← small_checks.2.1]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,hb⟩⟩
  have he := List.mem_singleton.mp hh
  have hf : m = 3 := by omega
  rw [he,hf] at hd
  exact (by decide : ¬120 ∣ 3*60) hd

end Septic.Price
