import Septic.MotionsLiftSlopes

/-! Записка 61. §6. Две независимые копии исходного поля с совпадающими параметрами всех сечений. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K] [Finite I]
    [Algebra F E] [Algebra E M]
    {t : I → M} {f : I → E} {g : E}

def intercepts (t : I → M) (f : I → E) (g : E) (i : I) := intercept (t i) (f i) g

theorem multiple_secants [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates f g))
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤) :
    ∃ (K : Type) (_ : Field K) (j : E ⊗[F] E →+* K) (u v : M →+* K),
      Function.Injective j ∧ (∀ i, u (t i) = v (t i)) ∧
      (∀ i, u (intercepts t f g i) = v (intercepts t f g i)) ∧
      ∀ a b : E, j (a ⊗ₜ[F] b) = u (algebraMap E M a) * v (algebraMap E M b) := by
  let A := E ⊗[F] E
  let L := FractionRing A
  let j := algebraMap A L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let l (x : E) := j (x ⊗ₜ[F] (1 : E))
  let m (x : E) := j ((1 : E) ⊗ₜ[F] x)
  have hg : Transcendental F g := hi.transcendental none
  have hn : l g-m g ≠ 0 := by
    unfold l m
    rw [← map_sub,map_ne_zero_iff j hj]
    exact nonZeroDivisors.ne_zero (tensor_difference hg)
  let r (i : I) := (m (f i)-l (f i))/(l g-m g)
  have he (i : I) : l (f i)+r i*l g = m (f i)+r i*m g := by
    have hh : r i*(l g-m g) = m (f i)-l (f i) := div_mul_cancel₀ _ hn
    linear_combination hh
  obtain ⟨u,hu,hu'⟩ := lift_slopes hi ht hm j hj he
  let c := Algebra.TensorProduct.comm F E E
  obtain ⟨v,hv,hv'⟩ := lift_slopes hi ht hm (j.comp c.toRingEquiv.toRingHom)
    (hj.comp c.injective) (r:=r) (fun i => (he i).symm)
  refine ⟨L,_,j,u,v,hj,fun i => (hu i).trans (hv i).symm,?_,fun a b => ?_⟩
  · intro i
    rw [intercepts,intercept,map_add,map_add,map_mul,map_mul,hu,hv,hu',hu',hv',hv']
    exact he i
  rw [hu',hv']
  change _ = j (a ⊗ₜ[F] (1:E)) * j ((1:E) ⊗ₜ[F] b)
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

end Septic.Motions
