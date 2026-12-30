import Septic.MotionsConstantParameter
import Septic.DifferentialCriterion
import Septic.FreeParameter
import Septic.GenericSecants

/-! Записка 61. §6. Свободный член общего пучка остаётся трансцендентным над неподвижными координатами и наклоном. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F B] [Algebra B Ω]
    [Algebra F Ω] [IsScalarTower F B Ω] {a : Ω} {f g : B} {ι : Type} {y : ι → B}

theorem tilt_derivation [CharZero B] (ha : Transcendental B a)
    (hf : Transcendental (adjoin F (Set.range y)) f) (g : B) :
    let M := B⟮a⟯
    let z := AdjoinSimple.gen B a
    ∃ d : Derivation F M M, d z = 0 ∧ (∀ i, d (algebraMap B M (y i)) = 0) ∧
      d (intercept z f g) ≠ 0 := by
  intro M z
  let T := adjoin F (Set.range y)
  obtain ⟨D,hD⟩ := coordinates_of_independent (algebraicIndependent_iff_transcendental.mpr hf)
  have he : D 0 f = 1 := by simpa using hD 0 0
  obtain ⟨d,hz,hd⟩ := constant_parameter ha ((D 0).restrictScalars F)
  refine ⟨d,hz,fun i => ?_,?_⟩
  · have hh : D 0 (y i) = 0 := (D 0).map_algebraMap
      (⟨y i,subset_adjoin F _ (Set.mem_range_self i)⟩ : T)
    rw [hd,Derivation.restrictScalars_apply,hh,map_zero]
  · have ht : Transcendental B z := fun h => ha (h.algHom M.val)
    intro h
    rw [intercept,map_add,d.leibniz,hz,smul_zero,add_zero,smul_eq_mul,hd,hd,
      Derivation.restrictScalars_apply,Derivation.restrictScalars_apply,he,map_one] at h
    let r := algebraMap B M (D 0 g)
    have hu : z * r = -1 := eq_neg_of_add_eq_zero_right h
    have hr : r ≠ 0 := fun h0 => by rw [h0,mul_zero] at hu;exact neg_ne_zero.mpr one_ne_zero hu.symm
    have ht' : z = algebraMap B M (-1 / D 0 g) := by
      rw [map_div₀,map_neg,map_one]; exact (eq_div_iff hr).mpr hu
    exact ht (ht' ▸ isAlgebraic_algebraMap _)

end Septic.Motions
