import Septic.AdditiveForm
import Septic.FormTest
import Septic.TraceBasis

/-! Записка 40, предложение 2. Для любого конечного набора троек
вложений и полиномиальных измерений на их формах есть один общий
образующий, на котором все измерения равны нулю. -/
namespace Septic
open Module IntermediateField

variable {k E A M : Type} [Field k] [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra E A] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
variable [IsAlgClosed k] {m : ℕ}

theorem finite_tests {t : E} (ht : Transcendental k t)
    {u : A} (hu : u ∉ (⊥ : IntermediateField E A))
    (σ : Fin m → Fin 3 → A →ₐ[E] M)
    (I : Fin m → Forms k M 3 → k) (hi : ∀ i, PolynomialTest (I i)) :
    ∃ c : Fin (m+1) → k, c ≠ 0 ∧
      let y := algebraMap E A (∑ j, c j • t^j.val) * u
      y ∉ (⊥ : IntermediateField E A) ∧ ∀ i, I i (orbitForm k (σ i) y) = 0 := by
  let v (i : Fin m) (a : Fin 3) (j : Fin (m+1)) :=
    algebraMap E M (t^j.val) * σ i a u
  obtain ⟨c,hc,h⟩ := simultaneous_zero (Nat.lt_succ_self m) I hi v
  refine ⟨c,hc,family_outside ht hu hc,fun i => ?_⟩
  simp only [orbitForm,family_values]
  exact h i

variable [FiniteDimensional E A]

theorem finite_polynomial_tests (ht : Algebra.trdeg k E ≠ 0) (ha : finrank E A = 7)
    (σ : Fin m → Fin 3 → A →ₐ[E] M)
    (I : Fin m → Forms k M 3 → k) (hi : ∀ i, PolynomialTest (I i)) :
    ∃ y : A, y ∉ (⊥ : IntermediateField E A) ∧ (minpoly E y).natDegree = 7 ∧
      ∀ i, I i (orbitForm k (σ i) y) = 0 := by
  letI : Algebra.Transcendental k E := trdeg_ne_zero_iff.mp ht
  obtain ⟨t,ht⟩ : ∃ t : E, Transcendental k t := Algebra.Transcendental.transcendental
  obtain ⟨u,hu⟩ : ∃ u : A, u ∉ (⊥ : IntermediateField E A) := by
    by_contra! h
    have hh : (⊤ : IntermediateField E A) = ⊥ := eq_bot_iff.mpr (fun x _ => h x)
    have he := IntermediateField.finrank_top' (F := E) (E := A)
    rw [hh,IntermediateField.finrank_bot,ha] at he
    contradiction
  obtain ⟨c,_,hy,h⟩ := finite_tests ht hu σ I hi
  exact ⟨_,hy,generates_seven E ha hy,h⟩

theorem finite_linear_tests (ht : Algebra.trdeg k E ≠ 0) (ha : finrank E A = 7)
    (σ : Fin 3 → A →ₐ[E] M) (I : Fin m → Forms k M 3 →ₗ[k] k) :
    ∃ y : A, y ∉ (⊥ : IntermediateField E A) ∧ (minpoly E y).natDegree = 7 ∧
      ∀ i, I i (orbitForm k σ y) = 0 :=
  finite_polynomial_tests ht ha (fun _ => σ) (fun i => I i) (fun i => linear_test (I i))

end Septic
