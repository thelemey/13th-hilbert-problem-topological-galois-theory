import Septic.CurveIndexBranchIndex

/-! Записка 04. §3. Каждая полная орбита даёт эффективный инвариантный дивизор. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable [FiniteDimensional F D]

theorem sheet_move (w u : Point k D) (g : Deck F) :
    g • u ∈ sheet F w ↔ u ∈ sheet F w := by
  rw [in_sheet,in_sheet]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨g⁻¹*r,by rw [mul_smul,hr,inv_smul_smul]⟩
  rintro ⟨r,rfl⟩
  exact ⟨g*r,mul_smul _ _ _⟩

theorem orbit_bundle (π : G ≃* Deck F) (hπ : ∀ g y, π g y = τ g y) (w : Point k D) :
    Bundle τ (Nat.card (orbit (Deck F) w)) := by
  let i : Point k D ↪ Valuation D ℤᵐ⁰ := ⟨Subtype.val,Subtype.val_injective⟩
  let T := (sheet F w).map i
  have hm (u : Point k D) : u.val ∈ T ↔ u ∈ sheet F w := by
    change i u ∈ (sheet F w).map i ↔ _
    exact mem_map' i
  let a := fun v => if v ∈ T then (1:ℤ) else 0
  have hs : Pic.Support k a T := by
    refine ⟨?_,fun v hv => Classical.byContradiction fun hn => hv (if_neg hn)⟩
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hv
    exact u.property
  refine ⟨a,T,hs,?_,?_,1,one_ne_zero,?_⟩
  · have hc : T.card = Nat.card (orbit (Deck F) w) := by
      letI : Finite (orbit (Deck F) w) := Finite.finite_mulAction_orbit w
      letI := Fintype.ofFinite (orbit (Deck F) w)
      simp [T,sheet,Nat.card_eq_fintype_card]
    rw [sum_congr rfl (fun v hv => show a v = 1 from if_pos hv),sum_const,
      nsmul_eq_mul,mul_one,hc]
  · intro g u
    have he : translate (τ g) u = (π g).symm • u := by
      apply Subtype.ext
      apply Valuation.ext
      intro y
      exact congrArg u.val (hπ g y).symm
    simp only [a,he,hm,sheet_move]
  intro u
  exact add_nonneg (order_nonneg _ (by rw [map_one])) (by unfold a;split <;> decide)

theorem bundle_index (π : G ≃* Deck F) (hπ : ∀ g y, π g y = τ g y) :
    Nat.setGcd {m | Bundle τ m} = constantIndex F := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_setGcd_iff.mpr
    rintro _ ⟨w,rfl⟩
    exact Nat.setGcd_dvd_of_mem (orbit_bundle π hπ w)
  exact Nat.dvd_setGcd_iff.mpr fun _ hb => index_divides π hπ hb

end Septic.CurveIndex
