import Septic.TorusGrid

/-! Записка 57. §5. В ультрастепени поля констант находятся координаты, независимые над всем прежним объемлющим полем. -/
namespace Septic.Torus
open Filter MvPolynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {ι : Type}

namespace Ultra
variable (U : Ultrafilter (ι → k))

theorem grid_eval (P : MvPolynomial ι M) :
    aeval (fun j => germHom U (fun x => algebraMap k M (x j))) P =
      germHom U (fun x => eval (algebraMap k M ∘ x) P) := by
  let f : MvPolynomial ι M →+* ((ι → k) → M) := Pi.ringHom
    (fun x => eval (algebraMap k M ∘ x))
  have he : (aeval (fun j => germHom U (fun x => algebraMap k M (x j))) :
      MvPolynomial ι M →ₐ[M] Ultra U M).toRingHom = (germHom U).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,RingHom.comp_apply]
      have hh : f (C c) = fun _ => c := funext fun x => eval_C (f:=algebraMap k M ∘ x) c
      rw [hh];rfl
    intro i
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,RingHom.comp_apply]
    have hh : f (X i) = fun x => algebraMap k M (x i) := funext fun _ => eval_X _
    rw [hh]
  exact DFunLike.congr_fun he P

theorem grid_basis (M : Type) [Field M] [Algebra k M] (ι : Type) [Infinite k] :
    ∃ (U : Ultrafilter (ι → k)) (x : ι → Ultra U M), AlgebraicIndependent M x ∧
      ∀ (A : IntermediateField k M) j, x j ∈ power U A := by
  obtain ⟨U,hU⟩ := grid_exists k M ι
  refine ⟨U,fun j => germHom U (fun x => algebraMap k M (x j)),?_,?_⟩
  · apply algebraicIndependent_iff.mpr
    intro P hP
    rw [grid_eval,germ_zero] at hP
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := (hP.and (hU P hn)).exists
    exact hx' hx
  intro A j
  exact (mem_product U (A:=fun _ => A)).mpr (Eventually.of_forall fun x => A.algebraMap_mem _)

end Ultra

end Septic.Torus
