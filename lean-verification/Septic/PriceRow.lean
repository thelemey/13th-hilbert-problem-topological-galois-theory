import Septic.PriceGenusRange
import Septic.PriceCastel

/-! Записка 58. §9. Проверка строки таблицы и точность минимума на расширенном множестве сигнатур. -/
namespace Septic.Price
variable {b h r g g₀ d t : ℕ} {es os fs : List ℕ}

structure Row where
  degree : ℕ
  upper : ℕ
  lower : ℕ
  deriving DecidableEq, Repr

def Row.check (q : Row) (b r : ℕ) (os : List ℕ) : Bool :=
  decide (castelFormula q.degree r = 2*q.upper ∧ q.upper < q.lower ∧ 4*q.upper < 4+b) &&
  ((shortLists os).all fun l => decide
    (2*b < defects b l → b ∣ q.degree * joinOrders l → 2*q.lower + 2*b ≤ 2 + defects b l)) &&
  ((shortLists os).any fun l => decide
    (2*b < defects b l ∧ b ∣ q.degree * joinOrders l ∧ 2*q.lower + 2*b = 2 + defects b l))

variable {q : Row}

theorem Row.exact_min (hq : q.check b r os = true) :
    (∀ l : List ℕ, (∀ e ∈ l, e ∈ os) → (l.length = 3 ∨ l.length = 4) →
       2*b < defects b l → b ∣ q.degree * joinOrders l → 2*q.lower + 2*b ≤ 2 + defects b l) ∧
    ∃ l : List ℕ, (∀ e ∈ l, e ∈ os) ∧ (l.length = 3 ∨ l.length = 4) ∧
      2*b < defects b l ∧ b ∣ q.degree * joinOrders l ∧ 2*q.lower + 2*b = 2 + defects b l := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hq
  constructor
  · intro l he ht
    obtain ⟨m,hm,hp⟩ := short_complete he ht
    have ha := hq.1.2 m hm
    rwa [defects_perm b hp,joinOrders_perm hp] at ha
  obtain ⟨l,hl,hh⟩ := hq.2
  rcases List.mem_append.mp hl with hm|hm
  · have hs := signatures_valid hm
    exact ⟨l,hs.2,Or.inl hs.1,hh⟩
  have hs := signatures_valid hm
  exact ⟨l,hs.2,Or.inr hs.1,hh⟩

theorem Row.exclude {s : ℕ} (hq : q.check b r os = true) (hb : 0 < b)
    (hr : 2 ≤ r) (hs : r ≤ s) (hg : 2 ≤ g) (he : ∀ e ∈ es, e ∈ os)
    (ho : ∀ e ∈ os, 2 ≤ e) (hd : b ∣ q.degree * joinOrders es) (hh : RH b g g₀ es)
    (hc : 2*g ≤ castelFormula q.degree s) : False := by
  have ham := Row.exact_min hq
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨h₁,h₂,h₃⟩ := hq.1.1
  rw [← castel_formula _ (hr.trans hs)] at hc
  have hl := hc.trans (castel_anti _ hs)
  rw [castel_formula _ hr,h₁] at hl
  obtain ⟨rfl,ht⟩ := genus_range hb hg (fun e h => ho e (he e h)) hh (by omega)
  rw [RH,mul_zero] at hh
  have := ham.1 es he ht (by omega) hd
  omega

end Septic.Price
