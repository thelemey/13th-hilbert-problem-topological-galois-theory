import Septic.CurveIndexCosetWeight
import Septic.CurveIndexSecondCoset

/-! Записка 04. §4. Невозможность малой степени для нулей сечения, сохраняемого подгруппой индекса семь. -/
namespace Septic.CurveIndex
open Finset MulAction
open scoped Classical
variable {G X : Type} [Group G] [Fintype G] [MulAction G X] {H : Subgroup G}

theorem low_weight {n : G → ℕ} {m : ℕ} {s : G}
    (hG : Nat.card G = 2520) (hH : Nat.card H = 360)
    (ho : ∀ g ∈ H, orderOf g ≤ 5) (hs : orderOf s ≤ 7)
    (hn : ∀ g, ∀ h ∈ H, n (g*h) = n g)
    (hp : 0 < n 1) (he : n s = n 1)
    (ht : ∑ g, n g ≤ orderOf s * m) (hm : m < 90) :
    s ∈ H ∧ orderOf s = 5 ∧ n 1 = 1 ∧ ∃ g : G, g⁻¹ * s * g ∈ H ∧ n g = 0 := by
  have hc : ∑ g, n g < 720 :=
    (ht.trans (Nat.mul_le_mul hs (show m ≤ 89 by omega))).trans_lt (by decide)
  have hl := coset_le hn 1
  rw [hH] at hl
  have hu (g : G) (hg : g ∉ H) : n g = 0 := by
    have hh := (two_cosets_le hn hg).trans_lt hc
    rw [hH] at hh
    omega
  have h₀ : s ∈ H := by
    by_contra hb
    have hv := hu s hb
    omega
  have hv : orderOf s = 5 := by
    have h₅ := ho s h₀
    by_contra heq
    have h₄ : orderOf s ≤ 4 := by omega
    have hh := (hl.trans ht).trans (Nat.mul_le_mul h₄ (show m ≤ 89 by omega))
    omega
  obtain ⟨g,hg,hc'⟩ := second_five hv hG hH
  exact ⟨h₀,hv,by omega,g,hc',hu g hg⟩

end Septic.CurveIndex
