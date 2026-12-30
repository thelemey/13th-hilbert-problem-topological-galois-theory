import Septic.QuarticMotionChart
import Septic.QuarticMotionSetting

/-! Записка 62. §5. Направление над E сохраняется при сопряжении с точностью до множителя. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

theorem Setting.composite_galois (s : Setting E a b z x) : IsGalois E M := by
  let L := septicField k a b z x
  letI := s.galois
  letI := stage_galois L s.base
  let S := stageField L E
  have ht : S.restrictScalars k = ⊤ := (stageField_eq L E).trans s.composite
  let j := AlgEquiv.ofBijective S.val ⟨S.val.injective,fun t =>
    ⟨⟨t,show t ∈ S.restrictScalars k from ht.symm ▸ mem_top⟩,rfl⟩⟩
  exact IsGalois.of_algEquiv j

def Defined (D : Derivation k M M) (E : IntermediateField k M) (a b z : M) : Prop :=
  let p := parameters (septic a b z) 3
  ∃ e, D (p e) ≠ 0 ∧ ∀ i, D (p i) / D (p e) ∈ E

theorem Defined.nonzero (h : Defined D E a b z) : D ≠ 0 := by
  obtain ⟨e,he,_⟩ := h
  rintro rfl
  exact he rfl

theorem Defined.invariant [CharZero M] (h : Defined D E a b z) (s : Setting E a b z x)
    (σ : M ≃ₐ[E] M) : ∃ c : M, c ≠ 0 ∧ Diagram.pullDerivative (σ.restrictScalars k) D = c • D := by
  let p := parameters (septic a b z) 3
  obtain ⟨e,he,hm⟩ := h
  have hp (i : Fin 3) : p i ∈ E := by
    rw [show p = _ from parameter_order a b z]
    have hc (j : Fin 3) : ![a,b,z] j ∈ E :=
      s.base (coeff_le_oriented k a b z x (subset_adjoin k _ (Set.mem_range_self j)))
    fin_cases i
    · exact hc 2
    · exact hc 1
    exact hc 0
  have hn : D (p e) ≠ 0 := he
  have hn' := (map_ne_zero_iff σ.symm σ.symm.injective).mpr hn
  refine ⟨σ.symm (D (p e)) / D (p e),div_ne_zero hn' hn,?_⟩
  apply velocities_inj s.family.basis
  funext i
  have hh : σ.symm (D (p i) / D (p e)) = D (p i) / D (p e) := σ.symm.commutes ⟨_,hm i⟩
  rw [map_div₀,div_eq_div_iff hn' hn] at hh
  change σ.symm (D (σ (p i))) = _ * D (p i)
  rw [show σ (p i) = p i from σ.commutes ⟨_,hp i⟩,div_mul_eq_mul_div,eq_div_iff hn,mul_comm _ (D (p i))]
  exact hh

end Septic.QuarticMotion
