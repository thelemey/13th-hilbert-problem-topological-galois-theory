import Mathlib.RingTheory.Nullstellensatz

/-! Записка 44, §9. На аффинном многообразии над алгебраически
замкнутым полем можно выбрать точку вне заданного собственного
замкнутого множества. Применяется к специализации коэффициентов тензора. -/
namespace Septic
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A]

theorem finite_evaluation (k A : Type) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Nontrivial A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  exact ⟨(IsAlgClosed.lift : (A ⧸ I) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k I)⟩

theorem finite_evaluation_ne [IsDomain A] {a : A} (ha : a ≠ 0) :
    ∃ j : A →ₐ[k] k, j a ≠ 0 := by
  have hj : (⊥ : Ideal A).jacobson = ⊥ :=
    isJacobsonRing_iff_prime_eq.mp (isJacobsonRing_of_finiteType (A := k)) ⊥ Ideal.bot_prime
  have hn : a ∉ (⊥ : Ideal A).jacobson := by rwa [hj,Ideal.mem_bot]
  rw [Ideal.jacobson,Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨I,⟨_,hI⟩,h⟩ := hn
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let f : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k I),fun he => h ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact f.injective (he.trans (map_zero f).symm)

end Septic
