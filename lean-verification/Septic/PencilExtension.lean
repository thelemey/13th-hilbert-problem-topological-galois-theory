import Septic.PencilCubic

/-! Записка 41, §8. Связи сохраняются при смене поля.
Независимость исходной пары исключает нулевую матрицу над F. -/
namespace Septic
open Submodule

variable {E F Ω : Type} [Field E] [Field F] [Field Ω] [Algebra E F]
    [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω]

theorem relation_extension (F : Type) [Field F] [Algebra E F] [Algebra F Ω] [IsScalarTower E F Ω]
    {x y : Ω} {U : Mat3 E} (hu : relationMap E x y U = 0) :
    relationMap F x y ((algebraMap E F).mapMatrix U) = 0 := by
  change (∑ i, ∑ j, algebraMap E F (U i j) • (x^i.val * y^j.val)) = 0
  simp only [Algebra.smul_def,← IsScalarTower.algebraMap_apply E F Ω]
  change (∑ i, ∑ j, U i j • (x^i.val * y^j.val)) = 0 at hu
  simpa only [Algebra.smul_def] using hu

theorem pencil_ne {U V : Mat3 E} (hv : V ≠ 0) (hu : U ∉ (E ∙ V)) (t : F) :
    (algebraMap E F).mapMatrix U + t • (algebraMap E F).mapMatrix V ≠ 0 := by
  intro h
  obtain ⟨i,j,hj⟩ : ∃ i j, V i j ≠ 0 := by
    by_contra! hz
    exact hv (Matrix.ext hz)
  let φ := algebraMap E F
  have he (r s : Fin 3) : φ (U r s) = -t * φ (V r s) := by
    have hh : φ (U r s) + t * φ (V r s) = 0 := congrArg (fun Z : Mat3 F => Z r s) h
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hh
  have hc : φ (U i j / V i j) = -t := by
    rw [map_div₀,he,mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hj)]
  apply hu
  apply mem_span_singleton.mpr
  refine ⟨U i j / V i j,?_⟩
  ext r s
  apply φ.injective
  change φ (U i j / V i j * V r s) = φ (U r s)
  rw [map_mul,hc,he]

def SingularRelation (E : Type) [Field E] [Algebra E Ω] (x y : Ω) : Prop :=
  ∃ U : Mat3 E, U ≠ 0 ∧ U.det = 0 ∧ relationMap E x y U = 0

theorem singular_of_parameter {x y : Ω} {U V : Mat3 E} (hv : V ≠ 0)
    (hu : U ∉ (E ∙ V)) (h₁ : relationMap E x y U = 0) (h₂ : relationMap E x y V = 0)
    (t : F) (ht : ((algebraMap E F).mapMatrix U + t • (algebraMap E F).mapMatrix V).det = 0) :
    SingularRelation F x y := by
  refine ⟨_,pencil_ne hv hu t,ht,?_⟩
  rw [map_add,map_smul,relation_extension F h₁,relation_extension F h₂,smul_zero,add_zero]

end Septic
