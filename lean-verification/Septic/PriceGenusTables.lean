import Septic.PriceTable

/-! Записка 58. §9. Все 19 пар границ. Вычисление проверяется ядром Lean. -/
namespace Septic.Price
variable {b h r g g₀ d t : ℕ} {es os fs : List ℕ}

def s6 : Table :=
  ⟨720,4,24,[2,3,4,5,6],
    [⟨12,15,79⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem s6_valid : s6.check = true := by decide +kernel

theorem s6_impossible (hh : 0 < h) (hl : h < 24) (hr : 4 ≤ r) (hg : 2 ≤ g)
    (he : ∀ e ∈ es, e ∈ [2,3,4,5,6]) (hd : 720 ∣ h * joinOrders es)
    (hf : RH 720 g g₀ es) (hc : 2*g ≤ castelFormula h r) : False :=
  Table.exclude s6_valid hh hl hr hg he hd hf hc

def a7 : Table :=
  ⟨2520,9,60,[2,3,4,5,6,7],
    [⟨6,0,1354⟩,⟨12,3,619⟩,⟨18,10,514⟩,⟨24,22,409⟩,⟨30,39,346⟩,⟨36,60,199⟩,⟨42,85,274⟩,⟨48,115,409⟩,⟨54,150,514⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem a7_valid : a7.check = true := by decide +kernel

theorem a7_impossible (hh : 0 < h) (hl : h < 60) (hr : 9 ≤ r) (hg : 2 ≤ g)
    (he : ∀ e ∈ es, e ∈ [2,3,4,5,6,7]) (hd : 2520 ∣ h * joinOrders es)
    (hf : RH 2520 g g₀ es) (hc : 2*g ≤ castelFormula h r) : False :=
  Table.exclude a7_valid hh hl hr hg he hd hf hc

def s7 : Table :=
  ⟨5040,13,120,[2,3,4,5,6,7,10,12],
    [⟨12,0,1447⟩,⟨24,11,1069⟩,⟨36,34,1027⟩,⟨48,69,817⟩,⟨60,116,691⟩,⟨72,175,397⟩,⟨84,246,547⟩,⟨96,329,817⟩,⟨108,424,1027⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem s7_valid : s7.check = true := by decide +kernel

theorem s7_impossible (hh : 0 < h) (hl : h < 120) (hr : 13 ≤ r) (hg : 2 ≤ g)
    (he : ∀ e ∈ es, e ∈ [2,3,4,5,6,7,10,12]) (hd : 5040 ∣ h * joinOrders es)
    (hf : RH 5040 g g₀ es) (hc : 2*g ≤ castelFormula h r) : False :=
  Table.exclude s7_valid hh hl hr hg he hd hf hc

end Septic.Price
