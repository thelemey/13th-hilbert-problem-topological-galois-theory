import Septic.CostTwistCoordinates
import Septic.AmbientFixed

/-! Записка 60. §4. Спуск элементарных симметрических многочленов от переставляемых линейных форм. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {F : IntermediateField k M}
open MvPolynomial

theorem polynomial_over [CharZero M] [IsAlgClosed M] {I : Type} {P : MvPolynomial I M}
    (h : ∀ σ : M ≃ₐ[F] M, MvPolynomial.map σ.toRingEquiv.toRingHom P = P) :
    ∃ Q : MvPolynomial I F, MvPolynomial.map (algebraMap F M) Q = P := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hu
  have he : P.coeff i ∈ F := by
    apply Descent.fixed_over
    intro σ
    have hh := congrArg (coeff i) (h σ)
    rw [coeff_map] at hh
    exact hh
  exact ⟨⟨_,he⟩,rfl⟩

theorem permuted_esymm {I : Type} {L : Fin n → MvPolynomial I M}
    {σ : M →+* M} {g : Equiv.Perm (Fin n)} (h : ∀ i, MvPolynomial.map σ (L i) = L (g i))
    (d : ℕ) : MvPolynomial.map σ (aeval L (esymm (Fin n) M d)) =
      aeval L (esymm (Fin n) M d) := by
  have he : (aeval (R:=M) L).comp (rename g) = aeval (R:=M) (L ∘ g) := by
    ext i
    simp
  calc
    _ = aeval (L ∘ g) (esymm (Fin n) M d) := by
      simp only [esymm,map_sum,map_prod,aeval_X,h,Function.comp_apply]
    _ = _ := by rw [← he,AlgHom.comp_apply,rename_esymm]

theorem descend_forms [CharZero M] [IsAlgClosed M] {I : Type} {L : Fin n → MvPolynomial I M}
    (h : ∀ σ : M ≃ₐ[F] M, ∃ g : Equiv.Perm (Fin n),
      ∀ i, MvPolynomial.map σ.toRingEquiv.toRingHom (L i) = L (g i)) (d : ℕ) :
    ∃ Q : MvPolynomial I F, MvPolynomial.map (algebraMap F M) Q =
      aeval L (esymm (Fin n) M d) := by
  apply polynomial_over
  intro σ
  obtain ⟨_,hg⟩ := h σ
  exact permuted_esymm hg d

end Septic.Cost
