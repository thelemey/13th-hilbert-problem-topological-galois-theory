import Septic.CurveIndexNinety
import Septic.CurveIndexOrbitLengths

/-! Записка 04. §§3, 6, 8. Совместные ограничения на положительную степень. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable [IsAlgClosed k] [CharZero k] [CharZero D]

theorem bundle_formula (h : CurveField k D) (e : G ≃* A7) (hi : Function.Injective τ) :
    Nat.setGcd {m | Bundle τ m} = constantIndex (fixedField τ.range) ∧
    constantIndex (fixedField τ.range) = 2520 / branchLcm (fixedField τ.range) ∧
    6 ∣ constantIndex (fixedField τ.range) := by
  letI : Finite G := Finite.of_injective _ e.injective
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  let F := fixedField τ.range
  letI : FiniteDimensional F D :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range D) D)
  let π : G ≃* Deck F :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv τ.range D)
  have he := π.symm.trans e
  refine ⟨bundle_index (τ:=τ) π (fun _ _ => rfl),?_,six_index h he⟩
  have hn : Nat.card (Deck F) = 2520 := (Nat.card_congr he.toEquiv).trans order_A7
  exact (constant_index (F:=F) h).trans (by rw [hn])

theorem bundle_bounds (h : CurveField k D) (e : G ≃* A7) (hi : Function.Injective τ)
    (hp : 0 < m) (hb : Bundle τ m) :
    6 ∣ m ∧ 90 ≤ m := by
  obtain ⟨he,_,hd⟩ := bundle_formula h e hi
  rw [← he] at hd
  exact ⟨hd.trans (Nat.setGcd_dvd_of_mem (s:={n | Bundle τ n}) hb),ninety e h hi hp hb⟩

theorem no_quadratic_degree (h : CurveField k D) (e : G ≃* A7) (hi : Function.Injective τ)
    (s : ℕ) : ¬ Bundle τ (2^s) := by
  intro hb
  have hd := (bundle_bounds h e hi (m:=2^s) (pow_pos (by decide) _) hb).1
  have hh := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 6) hd)
  exact (by decide : ¬ 3 ∣ (2:ℕ)) hh

end Septic.CurveIndex
