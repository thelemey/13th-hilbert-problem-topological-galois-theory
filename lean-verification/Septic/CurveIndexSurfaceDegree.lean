import Septic.CurveIndexSurfaceDimension
import Septic.CurveIndexSurfaceFaithful
import Septic.CostSectionLength

/-! Записка 04. §7. Степень 24 и трансверсальность общего сечения поверхности. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

theorem surface_degree {M : Type} [Field M] [CharZero M] [IsAlgClosed M]
    [CharZero k] [IsAlgClosed k] [Algebra k M] {A : Fin 7 × Fin 5 → M}
    (hi : AlgebraicIndependent k A) :
    Function.Injective (plane (m:=4) A) ∧
    (∀ t, t ≠ 0 → Moments 4 (plane (m:=4) A t) → t 0 ≠ 0) ∧
    (∀ t, PlaneSol (m:=4) A t → ∀ (g : Equiv.Perm (Fin 7)) (c : M),
      (∀ i, c*plane (m:=4) A t i = plane (m:=4) A t (g i)) → c = 1 ∧ g = 1) ∧
    Finite (PlanePoints (m:=4) A) ∧ Nat.card (PlanePoints (m:=4) A) = 24 ∧
    (∀ t, PlaneSol (m:=4) A t → aeval t (secantMatrix (m:=4) A t).det ≠ 0) ∧
    Nonempty ((RootRing M 5 ⧸ sectionIdeal (m:=4) A) ≃ₐ[M] (PlanePoints (m:=4) A → M)) ∧
    FiniteDimensional M (RootRing M 5 ⧸ sectionIdeal (m:=4) A) ∧
    Module.finrank M (RootRing M 5 ⧸ sectionIdeal (m:=4) A) = 24 := by
  let e : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv
  obtain ⟨hl,ha,hf,_⟩ := generic_section (m:=4) (r:=3) hi (by decide)
  obtain ⟨V,hV,hA⟩ := plane_place (m:=4) hi e
  obtain ⟨ht,hc⟩ := plane_count (m:=4) hi e (by decide)
  exact ⟨hl,ha,hf,ht,hc,fun _ h => section_det hA (by decide) h,
    section_length (m:=4) (r:=3) hi (by decide)⟩

end Septic.CurveIndex
