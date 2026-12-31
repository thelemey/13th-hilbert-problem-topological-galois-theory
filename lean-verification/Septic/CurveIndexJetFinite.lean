import Septic.CurveIndexJetFiber
import Mathlib.Data.Set.Card

/-! Записка 04. §7, лемма 4. Слой в проективной карте содержит не более одной орбиты. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}
variable [Fintype J]
variable {a b : I → k}

theorem jet_finite (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (ha : a ≠ 0) (m : ℕ) (t : I) :
    let S := {u : (J → k) × (I → k) | u.1 w = 1 ∧ (∀ g, g ≠ 1 → u.1 ≠ u.1 ∘ π g) ∧
      u.2 t = 1 ∧ ∃ c : k, ∀ f, JetSystem π R m f → jetValue f x a = c * jetValue f u.1 u.2}
    S.Finite ∧ S.ncard ≤ Fintype.card G := by
  intro S
  let B (g : G) := R g *ᵥ a
  let V (g : G) := (x ∘ (π g).symm, ((B g) t)⁻¹ • B g)
  have he : S ⊆ Set.range V := by
    rintro ⟨y,b⟩ ⟨hy,hf',ht,c,hc⟩
    obtain ⟨g,hg,hb⟩ := jet_fiber hw hx hf hy hf' ha hc
    have hn : c ≠ 0 := by
      obtain ⟨f,hs,hh⟩ := jet_no_basepoint R hw hx hf m ha
      intro hz
      exact hh ((hc f hs).trans (by rw [hz,zero_mul]))
    refine ⟨g,Prod.ext ?_ ?_⟩
    · change x ∘ (π g).symm = y
      rw [hg]
      funext i
      simp
    change ((B g) t)⁻¹ • B g = b
    change b t = 1 at ht
    rw [show B g = c • b from hb,Pi.smul_apply,smul_eq_mul,ht,mul_one,inv_smul_smul₀ hn]
  exact ⟨(Set.finite_range V).subset he,(Set.ncard_le_ncard he (Set.finite_range V)).trans
    (by rw [← Set.image_univ,← Nat.card_eq_fintype_card,← Set.ncard_univ]; exact Set.ncard_image_le)⟩

end Septic.CurveIndex
