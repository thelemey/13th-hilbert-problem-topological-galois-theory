import Septic.TimesSpan
import Septic.DerivativeEvaluation

/-! Записка 48. W(z) в поле одного корня. Определение через
все дифференцирования базы совпадает с формулой для трёх координат. -/
namespace Septic
open Module
variable {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A]

noncomputable def elementSpeed (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A] (z : A) :=
  (LinearMap.mul E A z⁻¹).comp (derivativeEval k E z)

noncomputable def elementW (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A] (z : A) : Submodule E A :=
  LinearMap.range (elementSpeed k E z) ⊔ Submodule.span E {1}

noncomputable def elementU (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A] (z : A) :=
  overlap z (elementW k E z)

theorem speed_eq (z : A) (d : Derivation k E E) :
    elementSpeed k E z d = prolong A d z / z := (div_eq_inv_mul _ _).symm

theorem mem_elementW {z w : A} :
    w ∈ elementW k E z ↔ ∃ (d : Derivation k E E) (a : E),
      w = prolong A d z / z + algebraMap E A a := by
  rw [elementW,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨d,rfl⟩,b,hb,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨d,a,by rw [speed_eq,Algebra.smul_def,mul_one]⟩
  · rintro ⟨d,a,rfl⟩
    exact ⟨_,⟨d,rfl⟩,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
      by rw [speed_eq,Algebra.smul_def,mul_one]⟩

theorem sample_expansion {n : ℕ} {u : Fin n → E} (hu : IsTranscendenceBasis k u)
    {d : Fin n → Derivation k E E} (hd : ∀ i j, d j (u i) = if i = j then 1 else 0)
    (δ : Derivation k E E) : δ = ∑ i, δ (u i) • d i := by
  apply sub_eq_zero.mp
  apply derivation_zero_of_basis hu
  intro i
  have he := map_sum (sampleDerivations k u) (fun j => δ (u j) • d j) Finset.univ
  have hh : sampleDerivations k u (∑ j, δ (u j) • d j) i = δ (u i) := by
    rw [he]
    simp [Finset.sum_apply,sampleDerivations,hd]
  exact sub_eq_zero.mpr hh.symm

theorem coordinate_W {u : Fin 3 → E} (hu : IsTranscendenceBasis k u)
    {d : Fin 3 → Derivation k E E} (hd : ∀ i j, d j (u i) = if i = j then 1 else 0) (z : A) :
    elementW k E z = Submodule.span E (Set.range (fun i => prolong A (d i) z / z)) ⊔
      Submodule.span E {1} := by
  unfold elementW
  congr 1
  apply le_antisymm
  · rintro _ ⟨δ,rfl⟩
    rw [sample_expansion hu hd δ,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul,speed_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨d i,speed_eq z (d i)⟩

end Septic
