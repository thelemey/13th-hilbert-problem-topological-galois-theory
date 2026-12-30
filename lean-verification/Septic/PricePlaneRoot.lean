import Septic.PriceCosetDescent
import Mathlib.Algebra.Polynomial.Lifts

/-! Записка 58. §3. Ограничение уравнения на прямую и степень поля корня. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
open Polynomial

theorem fixed_polynomial [CharZero M] [IsAlgClosed M] {q : M[X]}
    (h : ∀ (σ : M ≃ₐ[E] M) t, σ (eval t q) = eval (σ t) q) :
    ∀ n, q.coeff n ∈ E := by
  intro n
  apply fixed_over
  intro σ
  have he : q.map σ.toRingEquiv.toRingHom = q := by
    apply Polynomial.funext
    intro x
    obtain ⟨t,rfl⟩ := σ.surjective x
    change eval (σ.toRingEquiv.toRingHom t) _ = _
    rw [eval_map,eval₂_at_apply]
    exact h σ t
  change σ.toRingEquiv.toRingHom (q.coeff n) = _
  rw [← coeff_map,he]

theorem plane_root [CharZero M] [IsAlgClosed M] {q : M[X]}
    (h : ∀ (σ : M ≃ₐ[E] M) t, σ (eval t q) = eval (σ t) q)
    (hp : 0 < q.natDegree) :
    ∃ t : M, eval t q = 0 ∧ 0 < extensionDegree E (enlarge E t) ∧
      extensionDegree E (enlarge E t) ≤ q.natDegree := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root q (natDegree_pos_iff_degree_pos.mp hp).ne'
  have hl : q ∈ lifts (algebraMap E M) := (lifts_iff_coeff_lifts _).mpr
    fun n => ⟨⟨_,fixed_polynomial h n⟩,rfl⟩
  obtain ⟨p,rfl⟩ := (lifts_iff_set_range _).mp hl
  have hn : p ≠ 0 := by
    rintro rfl
    simp at hp
  have he : aeval t p = 0 := by rw [← eval_map_algebraMap];exact ht
  have hi : IsIntegral E t := IsAlgebraic.isIntegral ⟨p,hn,he⟩
  letI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨t,ht,?_⟩
  rw [enlarge,degree_restrict]
  refine ⟨finrank_pos,?_⟩
  rw [IntermediateField.adjoin.finrank hi,natDegree_map]
  exact natDegree_le_of_dvd (minpoly.dvd E t he) hn

end Septic.Price
