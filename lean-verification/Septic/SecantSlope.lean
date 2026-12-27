import Septic.TensorIndependent
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 44, §9. У двух независимых точек плоскости параметр
соединяющей прямой трансцендентен над полем каждой из них. -/
namespace Septic
open IntermediateField
open scoped IntermediateField TensorProduct
variable {F E K : Type} [Field F] [Field E] [Field K]

theorem secant_transcendental [Algebra E K] {x y r : K} {u v : E}
    (hi : AlgebraicIndependent E ![x,y])
    (he : algebraMap E K u + r*algebraMap E K v = x+r*y) :
    Transcendental E r := by
  intro hr
  let L := algebraicClosure E K
  let S := L⟮y⟯
  have ha := hi.extendScalars L
  have hb : Transcendental S x := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have hh := ha.transcendental_adjoin (s := {1}) (i := 0) (by simp)
    rw [Set.image_singleton] at hh
    exact hh
  have hm {z : K} (hz : z ∈ L) : z ∈ S := S.algebraMap_mem (⟨z,hz⟩ : L)
  have hn := hm (mem_algebraicClosure_iff.mpr hr)
  have hx : x ∈ S := by
    rw [show x = algebraMap E K u + r*algebraMap E K v - r*y by linear_combination -he]
    exact S.sub_mem (S.add_mem (hm (L.algebraMap_mem u))
      (S.mul_mem hn (hm (L.algebraMap_mem v)))) (S.mul_mem hn (mem_adjoin_simple_self L y))
  exact hb (isAlgebraic_algebraMap (⟨x,hx⟩ : S))

theorem tensor_secant [Algebra F E] [Algebra E K] {f g : E}
    (hi : AlgebraicIndependent F ![f,g]) (j : E ⊗[F] E →ₐ[E] K)
    (hj : Function.Injective j) {r : K}
    (he : j (f ⊗ₜ[F] (1 : E)) + r*j (g ⊗ₜ[F] (1 : E)) =
      j ((1 : E) ⊗ₜ[F] f)+r*j ((1 : E) ⊗ₜ[F] g)) : Transcendental E r := by
  have hu := (tensor_independent hi).map' (f := j) hj
  have hv : AlgebraicIndependent E ![j ((1 : E) ⊗ₜ[F] f),j ((1 : E) ⊗ₜ[F] g)] := by
    convert hu using 1
    funext i
    fin_cases i <;> rfl
  change j (algebraMap E _ f) + r*j (algebraMap E _ g) = _ at he
  rw [j.commutes,j.commutes] at he
  exact secant_transcendental hv he

end Septic
