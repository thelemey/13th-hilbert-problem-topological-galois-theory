import Septic.CyclicCaps
import Septic.CyclicHurwitz

/-! Записка 34, §4. Суммарная оценка для произвольного
конечного набора слоёв в формуле Римана–Гурвица. -/
namespace Septic.CyclicTarget
open Price Subgroup
variable {B : Bounds} {G H : Type} [Group G] [Group H]

theorem Valid.congr [Finite H] (e : G ≃* H) (h : Valid B H) : Valid B G := by
  have hn (x : G) (hx : x ≠ 1) : e x ≠ 1 :=
    (map_ne_one_iff e e.injective).mpr hx
  refine ⟨h.1,(Nat.card_congr e.toEquiv).trans h.2.1,?_,?_⟩
  · intro x hx
    have hc := h.2.2.1 _ (hn x hx)
    rw [e.orderOf_eq] at hc
    apply le_trans _ hc
    apply Nat.mul_le_mul_left
    let f : centralizer ({x} : Set G) → centralizer ({e x} : Set H) := fun g =>
      ⟨e g.val,mem_centralizer_singleton_iff.mpr (by
        rw [← map_mul,← map_mul,mem_centralizer_singleton_iff.mp g.property])⟩
    exact Nat.card_le_card_of_injective f (fun _ _ he =>
      Subtype.ext (e.injective (congrArg Subtype.val he)))
  intro x hx
  simpa only [e.orderOf_eq] using h.2.2.2 _ (hn x hx)

variable {X : Type} {s : Finset X} {f : X → ℤ} {w : X → ℕ}

def FiberData (B : Bounds) (f : X → ℤ) (w : X → ℕ) (i : X) : Prop :=
  ∃ n e : ℕ, n * e = B.size ∧ f i = (B.size:ℤ) - n ∧
    (e = 1 → w i = 0) ∧ (e ≠ 1 → e ∈ B.orders ∧ w i ≤ allowance B e)

theorem finite_data (hb : 0 < B.size) (hf : ∀ i ∈ s, FiberData B f w i) :
    ∃ es : List ℕ, (∀ e ∈ es, e ∈ B.orders) ∧
      ∑ i ∈ s, f i = (defects B.size es : ℤ) ∧
      ∑ i ∈ s, w i ≤ (es.map (allowance B)).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [defects]⟩
  | @insert i s hi ih =>
    obtain ⟨es,he,hs,hw⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨n,e,hne,h,hz,hl⟩ := hf i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h,hs]
    by_cases h1 : e = 1
    · rw [h1,mul_one] at hne
      rw [hz h1,zero_add]
      exact ⟨es,he,by omega,hw⟩
    obtain ⟨hm,ha⟩ := hl h1
    refine ⟨e::es,List.forall_mem_cons.mpr ⟨hm,he⟩,?_,?_⟩
    · have hp : 0 < e := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hne; omega)
      have hd : n = B.size/e := by rw [← hne,Nat.mul_div_cancel _ hp]
      have hd' := Nat.div_le_self B.size e
      rw [show defects B.size (e::es) = B.size-B.size/e + defects B.size es by simp [defects]]
      omega
    simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add ha hw

theorem total_bound {g t : ℕ} (hg : 136 ≤ g) (ht : g ≤ 270) (hv : check B = true)
    (hf : ∀ i ∈ s, FiberData B f w i)
    (hr : 2 * (g:ℤ) - 2 = (B.size:ℤ) * (2 * (t:ℤ) - 2) + ∑ i ∈ s, f i) :
    (∑ i ∈ s, w i) + 2 < 2*g := by
  have hb : 0 < B.size := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
    have := hv.1.1
    omega
  obtain ⟨es,he,hs,hw⟩ := finite_data hb hf
  refine lt_of_le_of_lt (Nat.add_le_add_right hw 2) (positive_margin (t:=t) hv hg ht he ?_)
  rw [hs,mul_sub,← mul_assoc,mul_comm (B.size:ℤ) 2] at hr
  have he' : 2*(g:ℤ)+2*(B.size:ℤ) = 2+2*(B.size:ℤ)*(t:ℤ)+(defects B.size es:ℤ) := by omega
  unfold RH
  exact_mod_cast he'

end Septic.CyclicTarget
