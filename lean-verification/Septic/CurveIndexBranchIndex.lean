import Septic.CurveIndexBranchOrbit
import Septic.CurveIndexOrbitGcd
import Septic.NinetyRatio

/-! Записка 04. §3. Индекс постоянных орбит вычисляется по всем порядкам инерции. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable [FiniteDimensional F D]

noncomputable def constantIndex (F : IntermediateField k D) :=
  Nat.setGcd (Set.range fun w : Point k D => Nat.card (orbit (Deck F) w))

theorem has_place [IsAlgClosed k] [CharZero D] (h : CurveField k D) :
    Nonempty (Point k D) := by
  letI : Algebra.Transcendental k D := by
    rw [Algebra.transcendental_iff_not_isAlgebraic,← trdeg_eq_zero_iff,h.trdeg]
    exact one_ne_zero
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R:=k) (A:=D)
  obtain ⟨u,_⟩ := have_pole h hx
  exact ⟨u⟩

theorem constant_index [IsAlgClosed k] [CharZero D] (h : CurveField k D) :
    constantIndex F = Nat.card (Deck F) / branchLcm F := by
  letI := has_place h
  exact orbit_gcd _ (fun w : Point k D => Nat.card (inertia F w)) Nat.card_pos
    (orbit_card F) (fun _ => branchLcm_dvd)

omit [FiniteDimensional F D] in
theorem constant_dvd (w : Point k D) :
    constantIndex F ∣ Nat.card (orbit (Deck F) w) :=
  Nat.setGcd_dvd_of_mem ⟨w,rfl⟩

theorem index_divides (π : G ≃* Deck F) (hπ : ∀ g y, π g y = τ g y) (hb : Bundle τ m) :
    constantIndex F ∣ m :=
  hb.orbits π hπ (fun w => constant_dvd w)

end Septic.CurveIndex
