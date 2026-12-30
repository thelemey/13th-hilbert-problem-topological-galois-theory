import Septic.TorusSplitting
import Septic.Reduction
import Mathlib.Algebra.Field.Power

/-! Записка 57. §2. Нормирование и знаки на единицах. Чётность всех показателей лоранова монома. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}

def Inertial (V : ValuationSubring Ω) (σ : G →* (Ω ≃ₐ[k] Ω)) : Prop :=
  ∀ g a t, Reduces V a t → Reduces V (σ g a) t

def Flips (σ : G →* (Ω ≃ₐ[k] Ω)) (x : Fin n → Ω) : Prop :=
  ∀ i, ∃ g, ∀ j, σ g (x j) = signed (bit i j) (x j)

theorem reduces_unit (hz : V.valuation z = 1) :
    ∃ t, Reduces V z t ∧ t ≠ 0 := by
  let a : V := ⟨z,V.mem_of_valuation_le_one z hz.le⟩
  exact ⟨_,⟨a,rfl,rfl⟩,(IsLocalRing.residue_ne_zero_iff_isUnit a).mpr
    ((V.valuation_eq_one_iff a).mpr hz)⟩

theorem no_unit_flip (h₂ : (2 : Resid V) ≠ 0) (hi : Inertial V σ)
    (hz : V.valuation z = 1) (g : G) : σ g z ≠ -z := by
  intro he
  obtain ⟨t,ht,hn⟩ := reduces_unit hz
  have ha := hi g z t ht
  rw [he] at ha
  have hb := (Reduces.zero V).sub ht
  rw [zero_sub,zero_sub] at hb
  have hh := hb.unique ha
  exact mul_ne_zero h₂ hn (by linear_combination -hh)

noncomputable def laurent (x : Fin n → Ω) (a : Fin n → ℤ) := ∏ j, x j ^ a j

theorem laurent_even (h₂ : (2 : Resid V) ≠ 0) (hi : Inertial V σ) (hf : Flips σ x)
    (a : Fin n → ℤ) (ha : V.valuation (laurent x a) = 1) (i : Fin n) : Even (a i) := by
  rcases Int.even_or_odd (a i) with h|h
  · exact h
  obtain ⟨g,hg⟩ := hf i
  exfalso
  apply no_unit_flip h₂ hi ha g
  unfold laurent
  rw [map_prod,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => x j ^ a j)
    (mem_univ i),map_zpow₀,hg,show signed (bit i i) (x i) = -x i by simp [bit,signed],
    h.neg_zpow,neg_mul]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [map_zpow₀,hg]
  simp [signed,bit,(mem_erase.mp hj).1]

end Septic.Torus
