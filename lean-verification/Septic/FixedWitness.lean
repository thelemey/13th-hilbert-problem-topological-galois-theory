import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Записки 02, 39. Теорема Артина на устойчивом подполе и степень
простого подрасширения. Явное действие на подполе строится из устойчивости. -/
namespace Septic
open MulAction IntermediateField
open scoped IntermediateField

/-- An element outside a subgroup moves a point of its fixed field.
The action on D need not come from a finite extension over the original constants. -/
theorem fixed_witness {G D : Type*} [Group G] [Finite G] [Field D]
    [MulSemiringAction G D] (faith : ∀ g : G, (∀ z : D, g • z = z) → g = 1)
    (H : Subgroup G) {g : G} (hg : g ∉ H) :
    ∃ z : D, (∀ h ∈ H, h • z = z) ∧ g • z ≠ z := by
  by_contra! h
  let F := FixedPoints.subfield H D
  let σ : D ≃ₐ[F] D := AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv G D g)
    (fun z => h z.val (fun a ha => z.property (⟨a, ha⟩ : H)))
  obtain ⟨a, ha⟩ := FixedPoints.toAlgAut_surjective H D σ
  have he : (a : G)⁻¹ * g = 1 := by
    apply faith
    intro z
    have hz : (a : G) • z = g • z := DFunLike.congr_fun ha z
    rw [mul_smul, ← hz, inv_smul_smul]
  exact hg ((inv_mul_eq_one.mp he) ▸ a.property)

variable {E M k G : Type} [Field E] [Field M] [Field k] [Algebra E M] [Algebra k M] [Group G]

/-- Restrict the action to the compressed field without assuming it is
an intermediate field over E. -/
def restrictAction (ρ : G →* (M ≃ₐ[E] M)) (D : IntermediateField k M)
    (stable : ∀ g : G, ∀ z ∈ D, ρ g z ∈ D) : MulSemiringAction G D where
  smul g z := ⟨ρ g z, stable g z z.property⟩
  one_smul z := Subtype.ext (by change ρ 1 z = _; rw [map_one]; rfl)
  mul_smul a b z := Subtype.ext (by change ρ (a * b) z = _; rw [map_mul]; rfl)
  smul_zero g := Subtype.ext (map_zero (ρ g))
  smul_one g := Subtype.ext (map_one (ρ g))
  smul_add g a b := Subtype.ext (map_add (ρ g) (a : M) (b : M))
  smul_mul g a b := Subtype.ext (map_mul (ρ g) (a : M) (b : M))

theorem subfield_witness [Finite G] (ρ : G →* (M ≃ₐ[E] M)) (D : IntermediateField k M)
    (stable : ∀ g : G, ∀ z ∈ D, ρ g z ∈ D)
    (faith : ∀ g : G, (∀ z ∈ D, ρ g z = z) → g = 1)
    (H : Subgroup G) {g : G} (hg : g ∉ H) :
    ∃ z ∈ D, (∀ h ∈ H, ρ h z = z) ∧ ρ g z ≠ z := by
  letI := restrictAction ρ D stable
  have hf : ∀ a : G, (∀ z : D, a • z = z) → a = 1 :=
    fun a ha => faith a (fun z hz => congrArg Subtype.val (ha ⟨z,hz⟩))
  obtain ⟨z,hz,hn⟩ := fixed_witness hf H hg
  exact ⟨z, z.property, fun a ha => congrArg Subtype.val (hz a ha),
    fun he => hn (Subtype.ext he)⟩

theorem fixing_simple (E : Type) [Field E] [Algebra E M] (x : M) :
    E⟮x⟯.fixingSubgroup = stabilizer (M ≃ₐ[E] M) x := by
  apply le_antisymm
  · intro σ h
    exact (mem_fixingSubgroup_iff _ _).mp h x (mem_adjoin_simple_self E x)
  · apply (IntermediateField.le_iff_le _ _).mp
    rw [adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_fixedField_iff]
    exact fun _ h => h

theorem degree_eq_orbit (E : Type) [Field E] [Algebra E M]
    [FiniteDimensional E M] [IsGalois E M] (x : M) :
    Module.finrank E E⟮x⟯ = Nat.card (orbit (M ≃ₐ[E] M) x) := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer (M ≃ₐ[E] M) x), ← fixing_simple]
  let H := E⟮x⟯.fixingSubgroup
  change Module.finrank E E⟮x⟯ = H.index
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  rw [H.index_mul_card, IsGalois.card_aut_eq_finrank]
  rw [show Nat.card H = _ from IsGalois.card_fixingSubgroup_eq_finrank E⟮x⟯,
    Module.finrank_mul_finrank]

end Septic
