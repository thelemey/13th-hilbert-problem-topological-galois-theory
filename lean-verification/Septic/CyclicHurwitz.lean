import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Septic.PriceGenusRange

/-! Записка 34, лемма 3. Оценка Гурвица из формулы
Римана–Гурвица с целочисленными индексами ветвления. -/
namespace Septic.CyclicTarget
open Price
variable {b g t a c d e : ℕ}

theorem upper_quot {n : ℕ} (h : n ≤ e) : n * (b/e) ≤ b :=
  (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le b e)

theorem lower_quot {n : ℕ} (hd : e ∣ b) (h : e ≤ n) : b ≤ n * (b/e) :=
  (Nat.mul_div_cancel' hd).ge.trans (Nat.mul_le_mul_right _ h)

theorem triangle (hg : 2 ≤ g) (ha : 2 ≤ a) (hc : a ≤ c) (hd : c ≤ d)
    (ua : a ∣ b) (uc : c ∣ b) (ud : d ∣ b)
    (hr : RH b g 0 [a,c,d]) : b ≤ 84*(g-1) := by
  simp [RH,defects] at hr
  have ha2 := upper_quot (b:=b) ha
  have hc2 := upper_quot (b:=b) (ha.trans hc)
  have hd2 := upper_quot (b:=b) (ha.trans (hc.trans hd))
  by_cases h4 : 4 ≤ c
  · have := upper_quot (b:=b) h4
    by_cases h5 : 5 ≤ d
    · have := upper_quot (b:=b) h5
      omega
    by_cases h3 : 3 ≤ a
    · have := upper_quot (b:=b) h3
      have := upper_quot (b:=b) (h4.trans hd)
      omega
    have := lower_quot ua (show a ≤ 2 by omega)
    have := lower_quot uc (show c ≤ 4 by omega)
    have := lower_quot ud (show d ≤ 4 by omega)
    omega
  by_cases h3 : 3 ≤ a
  · by_cases h : 4 ≤ d
    · have := upper_quot (b:=b) h3
      have := upper_quot (b:=b) (h3.trans hc)
      have := upper_quot (b:=b) h
      omega
    have := lower_quot ua (show a ≤ 3 by omega)
    have := lower_quot uc (show c ≤ 3 by omega)
    have := lower_quot ud (show d ≤ 3 by omega)
    omega
  have := lower_quot ua (show a ≤ 2 by omega)
  by_cases h : 3 ≤ c
  · by_cases h7 : 7 ≤ d
    · have := upper_quot (b:=b) h
      have := upper_quot (b:=b) h7
      omega
    have := lower_quot uc (show c ≤ 3 by omega)
    have := lower_quot ud (show d ≤ 6 by omega)
    omega
  have := lower_quot uc (show c ≤ 2 by omega)
  omega

theorem four (hg : 2 ≤ g) (ha : 2 ≤ a) (hc : a ≤ c) (hd : c ≤ d) (he : d ≤ e)
    (ua : a ∣ b) (uc : c ∣ b) (ud : d ∣ b) (ue : e ∣ b)
    (hr : RH b g 0 [a,c,d,e]) : b ≤ 84*(g-1) := by
  simp [RH,defects] at hr
  have := upper_quot (b:=b) ha
  have := upper_quot (b:=b) (ha.trans hc)
  have := upper_quot (b:=b) (ha.trans (hc.trans hd))
  have := upper_quot (b:=b) (ha.trans (hc.trans (hd.trans he)))
  by_cases h : 3 ≤ e
  · have := upper_quot (b:=b) h
    omega
  have := lower_quot ua (show a ≤ 2 by omega)
  have := lower_quot uc (show c ≤ 2 by omega)
  have := lower_quot ud (show d ≤ 2 by omega)
  have := lower_quot ue (show e ≤ 2 by omega)
  omega

theorem hurwitz {es : List ℕ} (hg : 2 ≤ g) (he : ∀ e ∈ es, 2 ≤ e ∧ e ∣ b)
    (hr : RH b g t es) : b ≤ 84*(g-1) := by
  by_contra hn
  obtain ⟨rfl,hl⟩ := genus_range (by omega : 0 < b) hg
    (fun e h => (he e h).1) hr (by omega)
  let fs := es.mergeSort (fun a b => decide (a ≤ b))
  have hp : fs.Perm es := List.mergeSort_perm _ _
  have hs : fs.Pairwise (· ≤ ·) := List.sorted_mergeSort' (· ≤ ·) es
  have hf : ∀ e ∈ fs, 2 ≤ e ∧ e ∣ b := fun e h => he e (hp.mem_iff.mp h)
  have hm : RH b g 0 fs := by unfold RH; rw [defects_perm b hp]; exact hr
  rw [← hp.length_eq] at hl
  apply hn
  clear hp he hr
  obtain _|⟨a,_|⟨c,_|⟨d,_|⟨e,_|⟨u,l⟩⟩⟩⟩⟩ := fs <;>
    simp [List.pairwise_cons] at hl hs hf
  · exact triangle hg hf.1.1 hs.1.1 hs.2 hf.1.2 hf.2.1.2 hf.2.2.2 hm
  exact four hg hf.1.1 hs.1.1 hs.2.1.1 hs.2.2 hf.1.2 hf.2.1.2 hf.2.2.1.2 hf.2.2.2.2 hm

variable {X : Type} {s : Finset X} {f : X → ℤ}

theorem finite_defects (hb : 0 < b)
    (hf : ∀ i ∈ s, ∃ n e : ℕ, n*e = b ∧ f i = (b:ℤ) - n) :
    ∃ es : List ℕ, (∀ e ∈ es, 2 ≤ e ∧ e ∣ b) ∧
      ∑ i ∈ s, f i = (defects b es : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [defects]⟩
  | @insert i s hi ih =>
    obtain ⟨es,he,hs⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨n,e,hne,h⟩ := hf i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi,h,hs]
    have hp : 0 < e := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hne; omega)
    have hd : n = b/e := by rw [← hne,Nat.mul_div_cancel _ hp]
    have hl := Nat.div_le_self b e
    by_cases h1 : e = 1
    · rw [h1,mul_one] at hne
      exact ⟨es,he,by omega⟩
    refine ⟨e::es,List.forall_mem_cons.mpr ⟨⟨by omega,⟨n,(Nat.mul_comm e n).trans hne |>.symm⟩⟩,he⟩,?_⟩
    have hh : defects b (e::es) = b-b/e + defects b es := by simp [defects]
    rw [hh]
    omega

theorem hurwitz_sum (hb : 0 < b) (hg : 2 ≤ g)
    (hf : ∀ i ∈ s, ∃ n e : ℕ, n*e = b ∧ f i = (b:ℤ) - n)
    (hr : 2 * (g:ℤ) - 2 = (b:ℤ) * (2 * (t:ℤ) - 2) + ∑ i ∈ s, f i) :
    b ≤ 84*(g-1) := by
  obtain ⟨es,he,hs⟩ := finite_defects hb hf
  apply hurwitz (t:=t) hg he
  rw [hs,mul_sub,← mul_assoc,mul_comm (b:ℤ) 2] at hr
  have he' : 2*(g:ℤ)+2*(b:ℤ) = 2+2*(b:ℤ)*(t:ℤ)+(defects b es:ℤ) := by omega
  unfold RH
  exact_mod_cast he'

end Septic.CyclicTarget
