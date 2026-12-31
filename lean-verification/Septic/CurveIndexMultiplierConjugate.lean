import Mathlib.RingTheory.Norm.Transitivity

/-! Записка 04. §2, лемма 3. Согласованность нормы с автоморфизмом пары полей. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]

theorem conjugate_norm [IsGalois E L] [FiniteDimensional E L]
    {s : E ≃ₐ[k] E} {t : L ≃ₐ[k] L}
    (h : ∀ a, t (algebraMap E L a) = algebraMap E L (s a)) (x : L) :
    s (Algebra.norm E x) = Algebra.norm E (t x) := by
  let f (g : L ≃ₐ[E] L) := ((t.symm.toRingEquiv.trans g.toRingEquiv).trans t.toRingEquiv)
  have he (g : L ≃ₐ[E] L) (a : E) : f g (algebraMap E L a) = algebraMap E L a := by
    change t (g (t.symm (algebraMap E L a))) = _
    have ht : t.symm (algebraMap E L a) = algebraMap E L (s.symm a) := by
      apply t.symm_apply_eq.mpr
      rw [h,s.apply_symm_apply]
    rw [ht,g.commutes,h,s.apply_symm_apply]
  let F (g : L ≃ₐ[E] L) := AlgEquiv.ofRingEquiv (he g)
  have hi : Function.Injective F := by
    intro g l hgl
    ext z
    have hh : t (g (t.symm (t z))) = t (l (t.symm (t z))) := DFunLike.congr_fun hgl (t z)
    rwa [t.symm_apply_apply,t.injective.eq_iff] at hh
  apply (algebraMap E L).injective
  rw [← h,Algebra.norm_eq_prod_automorphisms,Algebra.norm_eq_prod_automorphisms,map_prod]
  apply Fintype.prod_equiv (Equiv.ofBijective F (Finite.injective_iff_bijective.mp hi))
  intro g
  change t (g x) = t (g (t.symm (t x)))
  rw [t.symm_apply_apply]

end Septic.CurveIndex
