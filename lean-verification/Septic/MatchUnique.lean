import Septic.MatchTriple

/-! Записка 50. Лемма 2. Совпадение на тройке определяет множество всех совпадающих меток. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter

theorem three_zero (ht : Function.Injective t) (hs : s.card = 3) {a b c : M}
    (h : ∀ i ∈ s, a+b*t i+c*t i^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  have hd (m n : Label) (hm : m ∈ ({i,j,k} : Finset Label)) (hn : n ∈ ({i,j,k} : Finset Label))
      (hmn : m ≠ n) : b + c*(t m+t n) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (ht.ne hmn))
    linear_combination h m hm - h n hn
  have h₁ := hd i j (by simp) (by simp) hij
  have h₂ := hd i k (by simp) (by simp) hik
  have hc : c = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (ht.ne hjk))
    linear_combination h₁ - h₂
  have hb : b = 0 := by simpa [hc] using h₁
  exact ⟨by simpa [hc,hb] using h i (by simp),hb,hc⟩

theorem match_subset (ht : Function.Injective t) (hs : s.card = 3) {f g : Frame M}
    (hf : s ⊆ matched f t u) (hg : s ⊆ matched g t u) :
    matched f t u ⊆ matched g t u := by
  have he (m) (hm : m ∈ s) :
      f.e*g.b-g.e*f.b + (f.e*g.a+f.c*g.b-g.e*f.a-g.c*f.b)*t m +
        (f.c*g.a-g.c*f.a)*t m^2 = 0 := by
    have hu := mem_matched.mp (hf hm)
    have hv := mem_matched.mp (hg hm)
    unfold Matches at hu hv
    linear_combination (g.c*t m+g.e)*hu - (f.c*t m+f.e)*hv
  obtain ⟨h₀,h₁,h₂⟩ := three_zero ht hs he
  intro i hi
  rw [mem_matched] at hi ⊢
  apply mul_left_cancel₀ hi.finite
  unfold Matches at hi
  linear_combination (g.c*t i+g.e)*hi - h₀ - t i*h₁ - (t i)^2*h₂

theorem match_unique (ht : Function.Injective t) (hs : s.card = 3) {f g : Frame M}
    (hf : s ⊆ matched f t u) (hg : s ⊆ matched g t u) :
    matched f t u = matched g t u :=
  Subset.antisymm (match_subset ht hs hf hg) (match_subset ht hs hg hf)

end Septic.Descent
