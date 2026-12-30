import Septic.QuarticMotionCriterion
import Septic.QuarticMotionDefined

/-! Записка 62. §5. Спуск монического образующего при единственности второй прямой до проверки различия выходов. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

open Module

theorem descended_flat {c : M} {y : Label → M} (h : Flat (c • D) y) (hc : c ≠ 0) : Flat D y := by
  obtain ⟨r,t,h⟩ := h
  refine ⟨c⁻¹*r,c⁻¹*t,fun i => ?_⟩
  have hh := h i
  rw [Derivation.smul_apply,smul_eq_mul] at hh
  rw [mul_assoc,← mul_add,← hh,inv_mul_cancel_left₀ hc]

theorem test_descent [CharZero M] (s : Setting E a b z x) (h : Defined D E a b z)
    (hu : finrank M (space x (Second D x)) = 1) (hy : Flat D (values x (quartic u v w))) :
    u ∈ E ∧ v ∈ E ∧ w ∈ E := by
  letI := s.composite_galois
  have hc (i : Fin 3) : ![a,b,z] i ∈ E :=
    s.base (coeff_le_oriented k a b z x (subset_adjoin k _ (Set.mem_range_self i)))
  have hh (σ : M ≃ₐ[E] M) : σ u = u ∧ σ v = v ∧ σ w = w := by
    have fix (m : M) (hm : m ∈ E) : σ.symm m = m := σ.symm.commutes ⟨m,hm⟩
    have hz := conjugate_flat s.labels (σ.symm.restrictScalars k)
      (fix a (hc 0)) (fix b (hc 1)) (fix z (hc 2)) hy
    obtain ⟨c,hn,he⟩ := h.invariant s σ.symm
    rw [he] at hz
    have hd := quartic_degree u v w
    have ht := (descended_flat hz hn).second (quartic_degree ..).le
    obtain ⟨r,t,heq⟩ := one_generator hu (hy.second hd.le) (by omega) ht
    exact affine_quartic heq
  have hm (y : M) (hf : ∀ σ : M ≃ₐ[E] M, σ y = y) : y ∈ E := by
    have ht : y ∈ fixedField (⊤ : Subgroup (M ≃ₐ[E] M)) :=
      (mem_fixedField_iff _ _).mpr (fun σ _ => hf σ)
    rw [InfiniteGalois.fixedField_bot] at ht
    obtain ⟨t,rfl⟩ := mem_bot.mp ht
    exact t.property
  exact ⟨hm u (fun σ => (hh σ).1),hm v (fun σ => (hh σ).2.1),hm w (fun σ => (hh σ).2.2)⟩

end Septic.QuarticMotion
