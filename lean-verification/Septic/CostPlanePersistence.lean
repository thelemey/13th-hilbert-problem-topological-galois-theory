import Septic.CostPlaneSpecialization
import Septic.CostPerturbFinite
import Septic.CostSectionLength

/-! Записка 60. §4. Нижняя оценка для любого регулярного сечения и точная длина для всех сечений со стандартной редукцией. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

variable [IsAlgClosed M] [CharZero M]

theorem regular_lower (h : RegularPlane A) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) :
    Nonempty (Equiv.Perm (Fin m) ↪ PlanePoints A) := by
  obtain ⟨Ω,hΩ,ha,hc,B,W,j,hi,hB⟩ := perturb_finite A
  letI : CharZero (Resid W) := by
    constructor
    intro u v huv
    apply Nat.cast_injective (R:=M)
    apply j.injective
    simpa only [map_natCast] using huv
  have he (u) : j.symm.toRingHom ((j ∘ A) u) = A u := j.symm_apply_apply _
  obtain ⟨f⟩ := plane_lower hi e hr
  obtain ⟨g⟩ := regular_specialization (B:=j ∘ A) hB (h.transfer j.symm.toRingHom he)
  obtain ⟨l⟩ := plane_points_map j.symm.toRingHom (B:=j ∘ A) he
  exact ⟨(f.trans g).trans l⟩

open scoped Nat QuotientGroup

theorem standard_count [CharZero (Resid V)]
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) (hr : 0 < r) :
    Finite (PlanePoints A) ∧ Nat.card (PlanePoints A) = m ! := by
  obtain ⟨g⟩ := regular_lower (regular_of_place hA hr) e hr
  obtain ⟨f⟩ := plane_upper hA hr (g 1)
  haveI : Finite (PlanePoints A) := Finite.of_injective f f.injective
  have he := le_antisymm (Nat.card_le_card_of_injective f f.injective)
    (Nat.card_le_card_of_injective g g.injective)
  rw [Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin m)),Fintype.card_perm,Fintype.card_fin] at he
  exact ⟨inferInstance,he⟩

theorem standard_length [CharZero (Resid V)]
    {A : Fin (m+r) × Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin (m+r)}
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) (hr : 0 < r) :
    FiniteDimensional M (RootRing M (m+1) ⧸ sectionIdeal A) ∧
    Module.finrank M (RootRing M (m+1) ⧸ sectionIdeal A) = m ! := by
  obtain ⟨hf,hc⟩ := standard_count hA hr
  letI := Fintype.ofFinite (PlanePoints A)
  let f := section_product (A:=A) fun _ ht => section_det hA hr ht
  refine ⟨FiniteDimensional.of_injective f.toLinearMap f.injective,?_⟩
  rw [f.toLinearEquiv.finrank_eq,Module.finrank_pi,← Nat.card_eq_fintype_card,hc]

end Septic.Cost
