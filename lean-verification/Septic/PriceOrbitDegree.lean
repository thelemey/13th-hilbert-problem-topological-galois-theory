import Septic.PriceOrbitSum
import Septic.PriceBundle
import Septic.TameOrder
import Septic.TameOrbit

/-! Записка 58. §3. Делимость степени на общий делитель длин орбит. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}
    {r : ℕ} {a : D}

open MulAction Ninety Pic
open scoped Septic.Ninety
variable {F : IntermediateField k D} {d : ℕ}

theorem Bundle.orbits [FiniteDimensional F D] (π : G ≃* (D ≃ₐ[F] D))
    (hπ : ∀ g z, π g z = τ g z) (h : Bundle τ r)
    (hd : ∀ w : Place k D, d ∣ Nat.card (orbit (D ≃ₐ[F] D) w)) :
    d ∣ r := by
  obtain ⟨f,T,ht,he,hi,_⟩ := h
  let i : T ↪ Place k D := ⟨fun a => ⟨a.val,ht.valid a.val a.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun w : Place k D => w.val) h)⟩
  let S := T.attach.map i
  have hm (w : Place k D) (hw : f w.val ≠ 0) : w ∈ S :=
    mem_map.mpr ⟨⟨w.val,ht.cover _ hw⟩,mem_attach _ _,rfl⟩
  let u (w : Place k D) := f w.val
  have hu (g : D ≃ₐ[F] D) (w : Place k D) : u (g • w) = u w := by
    obtain ⟨a,ha⟩ := π.surjective g.symm
    have hw : g • w = translate (τ a) w := by
      apply Subtype.ext
      apply Valuation.ext
      intro z
      exact congrArg w.val ((congrArg (fun t : D ≃ₐ[F] D => t z) ha).symm.trans (hπ a z))
    unfold u
    rw [hw]
    exact hi _ _
  have hh : (d : ℤ) ∣ ∑ w ∈ S, u w :=
    orbit_sum_dvd u hu hd fun w _ hw g => hm _ (by change u _ ≠ 0;rw [hu];exact hw)
  have he' : (∑ w ∈ S, u w) = (r : ℤ) := by
    rw [show S = T.attach.map i from rfl,sum_map]
    exact (sum_attach T f).trans he
  rw [he'] at hh
  exact_mod_cast hh

theorem divisor_of_product {b e t : ℕ} (h : e ∣ b) (he : 0 < e) (ht : b ∣ t*e) :
    b/e ∣ t := by
  apply Nat.dvd_of_mul_dvd_mul_right he
  rwa [Nat.div_mul_cancel h]

end Septic.Price
