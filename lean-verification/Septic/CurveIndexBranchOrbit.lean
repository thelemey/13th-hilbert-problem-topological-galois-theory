import Septic.PriceBranchData

/-! Записка 04. §5. Орбита точки ветвления и постоянство порядка инерции. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {F : IntermediateField k D} {w u : Point k D}
    {m e i j : ℕ} {S T : Finset (Point k D)}

abbrev Deck (F : IntermediateField k D) := D ≃ₐ[F] D

noncomputable def sheet (F : IntermediateField k D) [Finite (Deck F)] (w : Point k D) :
    Finset (Point k D) :=
  letI : Finite (orbit (Deck F) w) := Finite.finite_mulAction_orbit w
  letI := Fintype.ofFinite (orbit (Deck F) w)
  (orbit (Deck F) w).toFinset

variable [Finite (Deck F)]

theorem in_sheet : u ∈ sheet F w ↔ ∃ g : Deck F, g • w = u := by
  letI : Finite (orbit (Deck F) w) := Finite.finite_mulAction_orbit w
  letI := Fintype.ofFinite (orbit (Deck F) w)
  unfold sheet
  rw [Set.mem_toFinset]
  rfl

theorem self_sheet (w : Point k D) : w ∈ sheet F w := in_sheet.mpr ⟨1,one_smul _ _⟩

theorem sheet_card (w : Point k D) :
    (sheet F w).card * Nat.card (inertia F w) = Nat.card (Deck F) := by
  letI : Finite (orbit (Deck F) w) := Finite.finite_mulAction_orbit w
  letI := Fintype.ofFinite (orbit (Deck F) w)
  rw [← orbit_card F w]
  simp [sheet,Nat.card_eq_fintype_card]

theorem sheet_same (hu : u ∈ sheet F w) : sheet F u = sheet F w := by
  obtain ⟨g,rfl⟩ := in_sheet.mp hu
  ext y
  rw [in_sheet,in_sheet]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*g,mul_smul a g w⟩
  rintro ⟨a,rfl⟩
  exact ⟨a*g⁻¹,by rw [mul_smul,inv_smul_smul]⟩

theorem sheet_order (hu : u ∈ sheet F w) :
    Nat.card (inertia F u) = Nat.card (inertia F w) := by
  have hh := sheet_card (F:=F) u
  rw [sheet_same hu] at hh
  exact Nat.mul_left_cancel (card_pos.mpr ⟨_,self_sheet _⟩) (hh.trans (sheet_card w).symm)

theorem disjoint_sheet (hn : Nat.card (inertia F w) ≠ Nat.card (inertia F u)) :
    Disjoint (sheet F w) (sheet F u) :=
  disjoint_left.mpr fun _ hw hu => hn ((sheet_order hw).symm.trans (sheet_order hu))

end Septic.CurveIndex
