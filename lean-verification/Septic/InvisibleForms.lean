import Septic.RootForms
import Septic.FiniteTests

/-! Записка 40, §2. Один образующий для всех упорядоченных троек.
На несжимаемом расширении сами формы ненулевые, хотя все заданные
измерения равны нулю. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    {x : Label → M} (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)
    [IsGalois E M] [CharZero M] [IsAlgClosed k]

include hρ hx in
theorem invisible_forms (hn : ¬HasCompression k ρ) (ht : Algebra.trdeg k E ≠ 0)
    (a : Label) {m : ℕ} (I : Triple → Fin m → Forms k M 3 → k)
    (hi : ∀ u i, PolynomialTest (I u i)) :
    ∃ (y : E⟮x a⟯) (σ : Triple → Fin 3 → E⟮x a⟯ →ₐ[E] M),
      y ∉ (⊥ : IntermediateField E E⟮x a⟯) ∧ (minpoly E y).natDegree = 7 ∧
      ∀ u : Triple, (∀ i, σ u i ⟨x a,mem_adjoin_simple_self E _⟩ = x (u i)) ∧
        orbitForm k (σ u) y ≠ 0 ∧ ∀ i, I u i (orbitForm k (σ u) y) = 0 := by
  classical
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  choose σ hσ using triple_embeddings ρ hρ a
  let e := (Fintype.equivFin (Triple × Fin m)).symm
  obtain ⟨y,hy,hd,h⟩ := finite_polynomial_tests ht (degree_seven ρ hρ hx a)
    (fun j => σ (e j).1) (fun j => I (e j).1 (e j).2) (fun j => hi _ _)
  refine ⟨y,σ,hy,hd,fun u => ⟨hσ u,root_form_nonzero ρ hρ hx hn a u (σ u) (hσ u) hy,?_⟩⟩
  intro i
  have hh := h (e.symm (u,i))
  rw [e.apply_symm_apply] at hh
  exact hh

end Septic
