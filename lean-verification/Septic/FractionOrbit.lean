import Septic.OrbitGenerators
import Septic.FractionValues
import Septic.RationalImages

/-! Записки 41 и 44. Дробь с коэффициентами базы, заданная на одной
метке и дающая значение вне базы, переносится на все семь меток.
Выходная семёрка разделяет метки. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M Ω : Type} [Field F] [Field M] [Field Ω] [Algebra F M] [Algebra F Ω]

theorem FractionValues.map {P Q : F[X]} {t z : Label → M} (h : FractionValues P Q t z)
    (j : M →ₐ[F] Ω) : FractionValues P Q (j ∘ t) (j ∘ z) := by
  constructor
  · intro i
    rw [Function.comp_apply,aeval_algHom_apply]
    exact (map_ne_zero_iff j j.injective).mpr (h.1 i)
  · intro i
    simp only [Function.comp_apply,aeval_algHom_apply,← map_mul,h.2]

theorem fraction_orbit {D : IntermediateField F Ω} [IsGalois F D]
    {π : A7 ≃* (D ≃ₐ[F] D)} {x : Label → D} (hπ : PermutesSeven π x)
    (hx : Function.Injective x) {z : Ω} (hz : z ∉ (⊥ : IntermediateField F Ω))
    (h : RationalImage F (x 0 : Ω) z) :
    ∃ (y : Label → D) (P Q : F[X]), PermutesSeven π y ∧ Function.Injective y ∧
      (y 0 : Ω) = z ∧ P.natDegree ≤ 2 ∧ Q.natDegree ≤ 2 ∧ FractionValues P Q x y := by
  obtain ⟨P,Q,hp,hq,_,hn,he⟩ := h
  let w := aeval (x 0) P / aeval (x 0) Q
  have hw : D.val w = z := by
    rw [he]
    simp only [w,map_div₀,← aeval_algHom_apply]
    rfl
  have hu : w ∈ F⟮x 0⟯ := by
    let A := F⟮x 0⟯
    let a : A := ⟨x 0,mem_adjoin_simple_self F _⟩
    have hh (R : F[X]) : aeval (x 0) R ∈ A := by
      have hh := (aeval a R).property
      change A.val (aeval a R) ∈ A at hh
      rw [← aeval_algHom_apply] at hh
      exact hh
    exact A.div_mem (hh P) (hh Q)
  have ho : w ∉ (⊥ : IntermediateField F D) := by
    intro hh
    obtain ⟨a,ha⟩ := mem_bot.mp hh
    exact hz (mem_bot.mpr ⟨a,(congrArg D.val ha).trans hw⟩)
  obtain ⟨y,⟨hy,hi,hy₀⟩,_⟩ := (label_generator_iff π hπ hx 0 w).mp ⟨hu,ho⟩
  have hn' : aeval (x 0) Q ≠ 0 := by
    intro hh
    have hu := congrArg D.val hh
    rw [← aeval_algHom_apply,map_zero] at hu
    exact hn hu
  refine ⟨y,P,Q,hy,hi,by rw [hy₀]; exact hw,hp,hq,fun i => ?_,fun i => ?_⟩
  · obtain ⟨g,hg⟩ := moveLabel 0 i
    rw [← hg,← hπ g 0,aeval_algHom_apply]
    exact (map_ne_zero_iff (π g) (π g).injective).mpr hn'
  · obtain ⟨g,hg⟩ := moveLabel 0 i
    rw [← hg,← hπ g 0,← hy g 0,hy₀,aeval_algHom_apply,aeval_algHom_apply,← map_mul]
    exact congrArg (π g) (mul_div_cancel₀ _ hn')

end Septic
