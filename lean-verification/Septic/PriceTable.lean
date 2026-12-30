import Septic.PriceRow

/-! Записка 58. §§8–9. Сводное исключение нестандартных размерностей при двух геометрических оценках. -/
namespace Septic.Price
variable {b h r g g₀ d t : ℕ} {es os fs : List ℕ}

structure Table where
  size : ℕ
  dim : ℕ
  limit : ℕ
  orders : List ℕ
  rows : List Row
  deriving Repr

def Table.check (T : Table) : Bool :=
  decide (0 < T.size ∧ 2 ≤ T.dim) &&
  (T.orders.all fun e => decide (2 ≤ e ∧ e ∣ T.size)) &&
  (T.rows.all fun q => q.check T.size T.dim T.orders) &&
  ((List.range T.limit).all fun h =>
    if 0 < h ∧ T.size ∣ h * joinOrders T.orders
    then T.rows.any fun q => decide (q.degree = h)
    else true)

theorem Table.complete {T : Table} (hv : T.check = true) (hh : 0 < h) (hl : h < T.limit)
    (he : ∀ e ∈ es, e ∈ T.orders) (hd : T.size ∣ h * joinOrders es) :
    ∃ q ∈ T.rows, q.degree = h := by
  have hc : joinOrders es ∣ joinOrders T.orders := joinOrders_dvd.mpr fun e hm =>
    joinOrders_dvd.mp (dvd_refl (joinOrders T.orders)) _ (he e hm)
  have hy := hd.trans (Nat.mul_dvd_mul_left h hc)
  simp only [check,Bool.and_eq_true,List.all_eq_true] at hv
  have hp := hv.2 h (List.mem_range.mpr hl)
  rw [if_pos ⟨hh,hy⟩] at hp
  simpa only [List.any_eq_true,decide_eq_true_eq] using hp

theorem Table.exclude {T : Table} (hv : T.check = true)
    (hh : 0 < h) (hl : h < T.limit) (hr : T.dim ≤ r) (hg : 2 ≤ g)
    (he : ∀ e ∈ es, e ∈ T.orders) (hd : T.size ∣ h * joinOrders es)
    (hf : RH T.size g g₀ es) (hc : 2*g ≤ castelFormula h r) : False := by
  obtain ⟨q,hq,rfl⟩ := Table.complete hv hh hl he hd
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hb,h₀⟩,ho⟩,ha⟩,_⟩ := hv
  exact Row.exclude (ha q hq) hb h₀ hr hg he (fun e h => (ho e h).1) hd hf hc

end Septic.Price
