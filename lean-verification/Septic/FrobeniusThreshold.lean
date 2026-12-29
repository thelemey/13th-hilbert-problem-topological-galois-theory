import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

/-! Записка 54. §2. Оптимальная целая граница для численного аргумента Хассе–Вейля и выбор точки вне ветвления. -/
namespace Septic.Frobenius
open Finset

theorem weil_margin {q : ℝ} (h : 78418 ≤ q) :
    1260 + 630 + 360 < q + 1 - 272 * Real.sqrt q := by
  have he := Real.sq_sqrt (show 0 ≤ q by linarith)
  have hc : (272 * Real.sqrt q)^2 < (q - 2249)^2 := by
    nlinarith [sq_nonneg (q - 78418)]
  by_contra! hh
  have hl : q - 2249 ≤ 272 * Real.sqrt q := by linarith
  exact hc.not_ge (sq_le_sq₀ (by linarith) (by linarith) |>.mpr hl)

theorem weil_sharp :
    (78417 : ℝ) + 1 - 272 * Real.sqrt 78417 < 1260 + 630 + 360 := by
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 78417)
  have hn := Real.sqrt_nonneg (78417 : ℝ)
  by_contra! hh
  have hl : 272 * Real.sqrt 78417 ≤ (78417 : ℝ) - 2249 := by linarith
  have hc := (sq_le_sq₀ (by linarith) (by norm_num)).mpr hl
  nlinarith

theorem unramified_point {q : ℕ} (hq : 78418 ≤ q)
    {G Y : Type} [Group G] [MulAction G Y] (fr : Y → Y) (branch : Finset Y)
    (hb : branch.card ≤ 1260 + 630 + 360)
    (twist : G → Finset Y) (hw : ∀ g, (q : ℝ) + 1 - 272 * Real.sqrt q ≤ (twist g).card)
    (hs : ∀ g, ∀ x ∈ twist g, fr x = g • x) (g : G) : ∃ x ∉ branch, fr x = g • x := by
  have hl := (weil_margin (q:=q) (by exact_mod_cast hq)).trans_le (hw g)
  have hc : 1260 + 630 + 360 < (twist g).card := by exact_mod_cast hl
  have hn : ¬ twist g ⊆ branch := fun he => hc.not_ge ((card_le_card he).trans hb)
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hn
  exact ⟨x,hx',hs _ _ hx⟩

end Septic.Frobenius
