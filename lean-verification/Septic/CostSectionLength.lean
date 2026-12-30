import Septic.CostSectionProduct

/-! Записка 60. §4. Координатная алгебра общего линейного сечения имеет размерность m! с учётом кратностей. -/
namespace Septic.Cost
open Finset MvPolynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ}
    {A : Fin (m+r) × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable [CharZero M]

open scoped Nat QuotientGroup
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k M] [IsAlgClosed M]

theorem section_length (hi : AlgebraicIndependent k A) (hr : 0 < r) :
    Nonempty ((RootRing M (m+1) ⧸ sectionIdeal A) ≃ₐ[M] (PlanePoints A → M)) ∧
    FiniteDimensional M (RootRing M (m+1) ⧸ sectionIdeal A) ∧
    Module.finrank M (RootRing M (m+1) ⧸ sectionIdeal A) = m ! := by
  let e : Fin m ⊕ Fin r ≃ Fin (m+r) := finSumFinEquiv
  obtain ⟨V,hV,hA⟩ := plane_place hi e
  obtain ⟨hf,hc⟩ := plane_count hi e hr
  letI := Fintype.ofFinite (PlanePoints A)
  let f := section_product (A:=A) fun _ ht => section_det hA hr ht
  refine ⟨⟨f⟩,FiniteDimensional.of_injective f.toLinearMap f.injective,?_⟩
  rw [f.toLinearEquiv.finrank_eq,Module.finrank_pi,← Nat.card_eq_fintype_card,hc]

theorem generic_section (hi : AlgebraicIndependent k A) (hr : 2 ≤ r) :
    Function.Injective (plane A) ∧
    (∀ t, t ≠ 0 → Moments m (plane A t) → t 0 ≠ 0) ∧
    (∀ t, PlaneSol A t → ∀ (g : Equiv.Perm (Fin (m+r))) (c : M),
      (∀ i, c*plane A t i = plane A t (g i)) → c = 1 ∧ g = 1) ∧
    FiniteDimensional M (RootRing M (m+1) ⧸ sectionIdeal A) ∧
    Module.finrank M (RootRing M (m+1) ⧸ sectionIdeal A) = m ! := by
  let e : Fin m ⊕ Fin r ≃ Fin (m+r) := finSumFinEquiv
  obtain ⟨V,hV,hA⟩ := plane_place hi e
  exact ⟨plane_injective hA (by omega),fun _ ht hm => (plane_affine_reduce hA ht hm).1,
    fun _ ht => (ht.free hi e hr).2.2,(section_length hi (by omega)).2⟩

end Septic.Cost
