import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Exponent

/-! Записка 58. §3. Делимость суммы инвариантных весов, в том числе отрицательных. -/
namespace Septic.Price
open Finset MulAction
open scoped Classical
variable {X H : Type} [Group H] [Finite H] [MulAction H X]
    {f : X → ℤ} {S : Finset X} {d : ℕ}

theorem orbit_sum_dvd (f : X → ℤ) (hf : ∀ g : H, ∀ x, f (g • x) = f x)
    (hd : ∀ x : X, d ∣ Nat.card (orbit H x))
    (hs : ∀ x ∈ S, f x ≠ 0 → ∀ g : H, g • x ∈ S) :
    (d : ℤ) ∣ ∑ x ∈ S, f x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hz : ∀ x ∈ S, f x = 0
    · rw [sum_eq_zero hz];exact dvd_zero _
    push Not at hz
    obtain ⟨x,hx,h₀⟩ := hz
    let O := orbit H x
    letI : Finite O := Finite.finite_mulAction_orbit x
    letI : Fintype O := Fintype.ofFinite O
    let T := O.toFinset
    have hm (y) : y ∈ T ↔ ∃ g : H, g • x = y := by
      rw [show T = O.toFinset from rfl,Set.mem_toFinset];rfl
    have hl : T ⊆ S := by
      intro y hy
      obtain ⟨g,rfl⟩ := (hm y).mp hy
      exact hs _ hx h₀ g
    have ht : S \ T ⊂ S := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 ((hm x).mpr ⟨1,one_smul _ _⟩)
    have hv (y) (hy : y ∈ S \ T) (hn : f y ≠ 0) (g : H) : g • y ∈ S \ T := by
      obtain ⟨hy',he⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hs _ hy' hn g,fun hh => he ?_⟩
      obtain ⟨r,hr⟩ := (hm _).mp hh
      exact (hm _).mpr ⟨g⁻¹*r,by rw [mul_smul,hr,inv_smul_smul]⟩
    rw [← sum_sdiff hl]
    refine dvd_add (ih _ ht hv) ?_
    have he (y) (hy : y ∈ T) : f y = f x := by
      obtain ⟨g,rfl⟩ := (hm _).mp hy
      exact hf g _
    have hc : T.card = Nat.card O := by simp [T,Nat.card_eq_fintype_card]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hc]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd x) _

end Septic.Price
