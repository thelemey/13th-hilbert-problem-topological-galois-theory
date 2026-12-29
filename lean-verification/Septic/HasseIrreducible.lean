import Septic.HasseRootDegree
import Septic.HasseGenerated
import Septic.SepticGroup

/-! Записка 55. §2. Неприводимость и сепарабельность из нижней оценки степени поля корня. -/
namespace Septic.HasseWitt
open Finset Frobenius IntermediateField Module Polynomial
open scoped Classical WithZero IntermediateField
variable {k K M : Type} [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M]
    [Algebra k M] [IsScalarTower k K M] {t : K} {x : M}
    (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)
variable [IsAlgClosed k] [CharP K 17] [CharP M 17]

noncomputable def family (t : K) := septic t t (t^6)

include ht hg

omit [CharP K 17] in
theorem minimal (hx : aeval x (family t) = 0) : family t = minpoly K x := by
  have hi : IsIntegral K x := ⟨family t,monic_septic _ _ _,hx⟩
  let A := K⟮x⟯
  let y : A := ⟨x,mem_adjoin_simple_self K x⟩
  let u := algebraMap K A t
  let j := IsScalarTower.toAlgHom k K A
  have ht' : Transcendental k u := fun h =>
    ht ((isAlgebraic_algHom_iff j j.injective).mp h)
  have he : f u u (u^6) y = 0 := by
    apply A.val.injective
    simpa [family,septic,y,u,f] using hx
  have hn := seven_lower he (root_curve ht hg hi) ht'
  unfold u at hn
  rw [parameter_degree_mul,hg,IntermediateField.finrank_top,one_mul] at hn
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (monic_septic _ _ _)
  · exact minpoly.dvd K x hx
  · rw [← IntermediateField.adjoin.finrank hi,degree_septic]
    exact hn

theorem irreducible : Irreducible (family t) := by
  have hd : (family t).natDegree = 7 := degree_septic _ _ _
  have hn : (family t).degree ≠ 0 := by
    intro he
    rw [natDegree_eq_of_degree_eq_some he] at hd
    contradiction
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (family t) hn
  rw [minimal ht hg hx]
  exact minpoly.irreducible (show IsIntegral K x from ⟨family t,monic_septic _ _ _,hx⟩)

theorem separable : (family t).Separable := by
  apply (separable_iff_derivative_ne_zero (irreducible ht hg)).mpr
  intro he
  have hv := eval_septic_derivative t t (t^6) 0
  rw [← family,he,map_zero] at hv
  have ht' : t ≠ 0 := by rintro rfl;exact ht isAlgebraic_zero
  exact pow_ne_zero 6 ht' (by simpa [fx] using hv.symm)

end Septic.HasseWitt
