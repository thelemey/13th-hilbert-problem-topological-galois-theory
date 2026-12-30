import Septic.PriceGenusRange
import Mathlib.Data.Nat.Totient

/-! Записка 34, §§3–4. Для каждого порядка d ограничим
φ(d)·|C(g)| при ord(g)=d. Такая оценка работает одновременно
для всех циклических подгрупп, по которым берётся фактор. -/
namespace Septic.CyclicTarget
open Price

structure Bounds where
  size : ℕ
  orders : List ℕ
  cap : ℕ → ℕ

def limits7 : Bounds :=
  ⟨2520,[2,3,4,5,6,7],fun d => if d = 2 then 48 else 144⟩

def limitsS : Bounds :=
  ⟨5040,[2,3,4,5,6,7,10,12],fun d => if d = 2 then 240 else if d = 3 then 144 else 48⟩

def limits8 : Bounds :=
  ⟨20160,[2,3,4,5,6,7,15],fun d =>
    if d = 2 then 384 else if d = 3 then 360 else if d = 7 then 42 else 40320⟩

def term (B : Bounds) (e d : ℕ) :=
  if 2 ≤ d ∧ d ∣ e then Nat.totient d * B.cap d else 0

def allowance (B : Bounds) (e : ℕ) :=
  ((List.range (e+1)).map (term B e)).sum / e

def check (B : Bounds) : Bool :=
  decide (1080 < B.size) &&
  (B.orders.all fun d => decide (2 ≤ d)) &&
  ((shortLists B.orders).all fun es =>
    let s := defects B.size es
    if 270 + 2*B.size ≤ s ∧ s ≤ 538 + 2*B.size then
      decide ((es.map (allowance B)).sum + 2*B.size < s)
    else true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem check7 : check limits7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem checkS : check limitsS = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem check8 : check limits8 = true := by decide +kernel

theorem positive_margin {B : Bounds} (hv : check B = true) {g t : ℕ} {es : List ℕ}
    (hl : 136 ≤ g) (hu : g ≤ 270) (he : ∀ e ∈ es, e ∈ B.orders)
    (hr : RH B.size g t es) :
    (es.map (allowance B)).sum + 2 < 2*g := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hb,ho⟩,hc⟩ := hv
  obtain ⟨rfl,ht⟩ := genus_range (by omega : 0 < B.size) (show 2 ≤ g by omega)
    (fun e h => ho e (he e h)) hr (by omega)
  obtain ⟨fs,hf,hp⟩ := short_complete he ht
  specialize hc fs hf
  unfold RH at hr
  rw [mul_zero,add_zero] at hr
  change (if 270 + 2*B.size ≤ defects B.size fs ∧ defects B.size fs ≤ 538 + 2*B.size
    then decide ((fs.map (allowance B)).sum + 2*B.size < defects B.size fs) else true) = true at hc
  rw [defects_perm _ hp,if_pos (by omega),decide_eq_true_eq,(hp.map (allowance B)).sum_eq] at hc
  omega

end Septic.CyclicTarget
