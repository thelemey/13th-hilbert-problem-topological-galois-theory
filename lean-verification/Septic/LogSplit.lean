import Septic.LogField

/-! Записка 48. Вложения коммутируют с продолженными
дифференцированиями. После расщепления W(z) совпадает с W семёрки. -/
namespace Septic
open Module
variable {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A]
variable {M : Type} [Field M] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra.IsAlgebraic E M] (σ : Label ↪ (A →ₐ[E] M))

theorem prolong_hom (j : A →ₐ[E] M) (δ : Derivation k E E) (x : A) :
    j (prolong A δ x) = prolong M δ (j x) := by
  letI : Differential E := ⟨δ.restrictScalars ℤ⟩
  letI : Differential A := ⟨(prolong A δ).restrictScalars ℤ⟩
  letI : Differential M := ⟨(prolong M δ).restrictScalars ℤ⟩
  letI : DifferentialAlgebra E A := ⟨prolong_spec δ⟩
  letI : DifferentialAlgebra E M := ⟨prolong_spec δ⟩
  exact Differential.algHom_deriv' j j.injective x

theorem prolong_span [CharZero M] (ht : Algebra.trdeg k E = 3)
    (D : Derivation k M M) :
    ∃ (d : Fin 3 → Derivation k E E) (s : Fin 3 → M), D = ∑ i, s i • prolong M (d i) := by
  obtain ⟨b,hb⟩ := finite_coordinates (n := 3) ht
  obtain ⟨d,hd⟩ := coordinates_of_independent hb.1
  let u := algebraMap E M ∘ b
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  have hu : IsTranscendenceBasis k u :=
    (hb.1.map' (f := IsScalarTower.toAlgHom k E M) (algebraMap E M).injective).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hm])
  have he (i j) : prolong M (d j) (u i) = if i = j then 1 else 0 := by
    rw [show u i = algebraMap E M (b i) from rfl,prolong_spec (d j) (b i),hd]
    simp
  exact ⟨d,D ∘ u,sample_expansion hu he D⟩

theorem slots_speed (z : A) (δ : Derivation k E E) :
    slots σ (elementSpeed k E z δ) = logSpeed k (slots σ z) (prolong M δ) := by
  funext i
  rw [speed_eq]
  change σ i _ = _ / _
  rw [map_div₀,prolong_hom]
  rfl

theorem split_W [CharZero M] (ht : Algebra.trdeg k E = 3) (z : A) :
    splitSpan σ (elementW k E z) = logSpan k (slots σ z) := by
  apply le_antisymm
  · apply (splitSpan_le σ).mpr
    intro w hw
    obtain ⟨d,a,rfl⟩ := mem_elementW.mp hw
    refine mem_logSpan.mpr ⟨prolong M d,algebraMap E M a,fun i => ?_⟩
    rw [slots,map_add,map_div₀,prolong_hom,(σ i).commutes]
    rfl
  · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · rintro _ ⟨D,rfl⟩
      obtain ⟨d,s,rfl⟩ := prolong_span (M := M) ht D
      rw [map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul,← slots_speed]
      exact Submodule.smul_mem _ _ (slots_mem σ (show elementSpeed k E z (d i) ∈ elementW k E z
        from Submodule.mem_sup_left ⟨d i,rfl⟩))
    · have he : slots σ 1 = 1 := funext fun i => map_one (σ i)
      rw [← he]
      exact slots_mem σ (show (1:A) ∈ elementW k E z from Submodule.mem_sup_right
        (Submodule.subset_span (by simp)))

end Septic
