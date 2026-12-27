import Septic.UltraCurve
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 47. Семейство меток выбирается в исходном поле,
а корни кубики можно рассматривать в его алгебраическом замыкании. -/
namespace Septic
open Filter
variable {ι M : Type} [Field M] {U : Ultrafilter ι}
open scoped Ultra
variable {N : Type} [Field N] [Algebra M N]

def ultraEmbedding (U : Ultrafilter ι) (M N : Type) [Field M] [Field N] [Algebra M N] :
    Ultra U M →ₐ[M] Ultra U N where
  toFun := Germ.map (algebraMap M N)
  map_zero' := (large_eq (fun _ => algebraMap M N 0) 0).mpr
    (Eventually.of_forall fun _ => map_zero _)
  map_one' := (large_eq (fun _ => algebraMap M N 1) 1).mpr
    (Eventually.of_forall fun _ => map_one _)
  map_add' x y := by
    obtain ⟨f,rfl⟩ := germ_surjective U M x
    obtain ⟨g,rfl⟩ := germ_surjective U M y
    let j := algebraMap M N
    exact (large_eq (fun i => j (f i + g i)) (fun i => j (f i) + j (g i))).mpr
      (Eventually.of_forall fun _ => map_add _ _ _)
  map_mul' x y := by
    obtain ⟨f,rfl⟩ := germ_surjective U M x
    obtain ⟨g,rfl⟩ := germ_surjective U M y
    let j := algebraMap M N
    exact (large_eq (fun i => j (f i * g i)) (fun i => j (f i) * j (g i))).mpr
      (Eventually.of_forall fun _ => map_mul _ _ _)
  commutes' _ := rfl

theorem ultra_extend [Algebra.IsAlgebraic M N] {σ : Type} {x : σ → Ultra U M}
    (hi : AlgebraicIndependent M x) :
    AlgebraicIndependent N (ultraEmbedding U M N ∘ x) := by
  let j := ultraEmbedding U M N
  exact ((j.algebraicIndependent_iff j.injective).mpr hi).extendScalars N

end Septic
