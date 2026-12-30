import Septic.QuarticMotionDiagonal
import Septic.QuarticMotionRatioVolume

/-! Записка 62. §8. Два независимых отношения дают полную карту касательного пространства. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]
variable {d : Label → M} {l : Label}

variable [CharZero M]

omit [CharZero M] in
theorem tangent_derivative (hd : BlockSums q d) (D : Derivation k M M) :
    BlockSums q (D ∘ d) := by
  intro a
  simpa only [map_sum,map_zero,Function.comp_def] using congrArg D (hd a)

theorem direction_chart (hc : (univ.image q).card = 4) (hd : BlockSums q d)
    (hi : d i ≠ 0) (hh : AlgebraicIndependent k ![d j / d i,d l / d i])
    (hy : BlockSums q y) (hi' : y i = 0) (hj : y j = 0) (hl : y l = 0) :
    y = 0 := by
  let f (z : Label) := d z / d i
  have hf : BlockSums q f := by
    intro a
    simp only [f,div_eq_mul_inv,← sum_mul,hd a,zero_mul]
  obtain ⟨D,hD⟩ := coordinates_of_independent hh
  let a : Tangent q := ⟨f,tangent_iff.mpr hf⟩
  let b (m : Fin 2) : Tangent q :=
    ⟨D m ∘ f,tangent_iff.mpr (tangent_derivative hf (D m))⟩
  let L : Tangent q →ₗ[M] (Fin 3 → M) :=
    LinearMap.pi fun n => (LinearMap.proj (![i,j,l] n)).comp (Tangent q).subtype
  have h₀ : f i = 1 := div_self hi
  have h₁ : D 0 (f j) = 1 := hD 0 0
  have h₂ : D 0 (f l) = 0 := hD 1 0
  have h₃ : D 1 (f j) = 0 := hD 0 1
  have h₄ : D 1 (f l) = 1 := hD 1 1
  have hs : Function.Surjective L := by
    intro u
    refine ⟨u 0 • a + (u 1-u 0*f j) • b 0 + (u 2-u 0*f l) • b 1,?_⟩
    funext n
    change u 0 * f (![i,j,l] n) + (u 1-u 0*f j) * D 0 (f (![i,j,l] n)) +
      (u 2-u 0*f l) * D 1 (f (![i,j,l] n)) = u n
    fin_cases n <;> simp [h₀,h₁,h₂,h₃,h₄]
  have hu : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Tangent,inner_dimension hc,finrank_pi,Fintype.card_fin])).mpr hs
  have he : L ⟨y,tangent_iff.mpr hy⟩ = L 0 := by
    rw [map_zero]
    funext n
    change y (![i,j,l] n) = 0
    fin_cases n
    · exact hi'
    · exact hj
    exact hl
  exact congrArg Subtype.val (hu he)

end Septic.QuarticMotion
