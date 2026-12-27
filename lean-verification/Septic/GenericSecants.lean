import Septic.SecantSlope
import Septic.RationalParameter
import Septic.TensorDifference

/-! Записка 44, §9. На двух независимых копиях поля рациональный
параметр можно отправить в один и тот же наклон. Тогда свободные
члены также совпадут. -/
namespace Septic
open IntermediateField
open scoped IntermediateField TensorProduct
variable {F E M K : Type} [Field F] [Field E] [Field M] [Field K]
    [Algebra F E] [Algebra E M] {t : M} {f g : E}

def intercept (t : M) (f g : E) := algebraMap E M f+t*algebraMap E M g

theorem lift_secant (hi : AlgebraicIndependent F ![f,g]) (ht : Transcendental E t)
    (hm : E⟮t⟯ = ⊤) (j : E ⊗[F] E →+* K) (hj : Function.Injective j) {r : K}
    (he : j (f ⊗ₜ[F] (1 : E)) + r*j (g ⊗ₜ[F] (1 : E)) =
      j ((1 : E) ⊗ₜ[F] f)+r*j ((1 : E) ⊗ₜ[F] g)) :
    ∃ u : M →+* K, u t = r ∧ ∀ x : E, u (algebraMap E M x) = j (x ⊗ₜ[F] (1 : E)) := by
  letI : Algebra E K := (j.comp (algebraMap E (E ⊗[F] E))).toAlgebra
  let a : E ⊗[F] E →ₐ[E] K := { j with commutes' := fun _ => rfl }
  have hr := tensor_secant hi a hj he
  obtain ⟨u,hu⟩ := rational_parameter ht hm hr
  exact ⟨u.toRingHom,hu,fun x => u.commutes x⟩

theorem generic_secants [IsAlgClosed F] (hi : AlgebraicIndependent F ![f,g])
    (ht : Transcendental E t) (hm : E⟮t⟯ = ⊤) :
    ∃ (K : Type) (_ : Field K) (j : E ⊗[F] E →+* K) (u v : M →+* K),
      Function.Injective j ∧ u t = v t ∧ u (intercept t f g) = v (intercept t f g) ∧
      ∀ a b : E, j (a ⊗ₜ[F] b) = u (algebraMap E M a) * v (algebraMap E M b) := by
  let A := E ⊗[F] E
  letI : IsDomain A := integral_product F E E
  let L := FractionRing A
  let j := algebraMap A L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let l (x : E) := j (x ⊗ₜ[F] (1 : E))
  let m (x : E) := j ((1 : E) ⊗ₜ[F] x)
  have hg : Transcendental F g := hi.transcendental 1
  have hn : l g-m g ≠ 0 := by
    unfold l m
    rw [← map_sub,map_ne_zero_iff j hj]
    exact nonZeroDivisors.ne_zero (tensor_difference hg)
  let r := (m f-l f)/(l g-m g)
  have he : l f+r*l g = m f+r*m g := by
    have hh : r*(l g-m g) = m f-l f := div_mul_cancel₀ _ hn
    linear_combination hh
  obtain ⟨u,hu,hu'⟩ := lift_secant hi ht hm j hj he
  let c := Algebra.TensorProduct.comm F E E
  obtain ⟨v,hv,hv'⟩ := lift_secant hi ht hm (j.comp c.toRingEquiv.toRingHom)
    (hj.comp c.injective) (r := r) he.symm
  refine ⟨L,_,j,u,v,hj,hu.trans hv.symm,?_,fun a b => ?_⟩
  · rw [intercept,map_add,map_add,map_mul,map_mul,hu,hv,hu',hu',hv',hv']
    exact he
  · rw [hu',hv']
    change _ = j (a ⊗ₜ[F] (1 : E)) * j ((1 : E) ⊗ₜ[F] b)
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

end Septic
