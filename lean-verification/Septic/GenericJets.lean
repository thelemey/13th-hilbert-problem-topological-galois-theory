import Septic.HermiteSeven
import Septic.OpenLinear

/-! Записка 47, лемма 2. Существование одного многочлена над k
для произвольного непустого главного открытого условия над M. -/
namespace Septic
open Polynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {w v : Label → M}

theorem extend_coefficients (c : Fin 14 → k) :
    ((degreeLTEquiv M 14).symm (algebraMap k M ∘ c)).val =
    ((degreeLTEquiv k 14).symm c).val.map (algebraMap k M) := by
  let p := (degreeLTEquiv k 14).symm c
  have hp : p.val.map (algebraMap k M) ∈ degreeLT M 14 :=
    mem_degreeLT.mpr (degree_map_le.trans_lt (mem_degreeLT.mp p.property))
  apply congrArg Subtype.val (show (degreeLTEquiv M 14).symm (algebraMap k M ∘ c) =
    (⟨_,hp⟩ : degreeLT M 14) from ?_)
  apply (degreeLTEquiv M 14).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change algebraMap k M (c j) = (p.val.map (algebraMap k M)).coeff j
  rw [coeff_map]
  exact congrArg (algebraMap k M) (congrFun ((degreeLTEquiv k 14).apply_symm_apply c) j).symm

def curveJet (d : Derivation k M M) (t : Label → M) : Label ⊕ Label → M :=
  Sum.elim t (d ∘ t)

def polynomialLabels (P : k[X]) (w : Label → M) (i : Label) : M := aeval (w i) P

theorem sevenJets_coefficients (d : Derivation k M M) (w : Label → M) (c : Fin 14 → k) :
    sevenJets w (d ∘ w) (algebraMap k M ∘ c) =
      curveJet d (polynomialLabels ((degreeLTEquiv k 14).symm c).val w) := by
  funext j
  cases j <;> simp only [sevenJets,LinearMap.coe_mk,AddHom.coe_mk,extend_coefficients,
    derivative_map,eval_map,curveJet,polynomialLabels,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,Derivation.map_aeval,smul_eq_mul] <;> rfl

theorem generic_jets [Infinite k] (d : Derivation k M M) (hw : Function.Injective w)
    (hd : ∀ i, d (w i) ≠ 0) {F : MvPolynomial (Label ⊕ Label) M} (hF : F ≠ 0) :
    ∃ P : k[X], P.natDegree ≤ 13 ∧
      MvPolynomial.eval (curveJet d (polynomialLabels P w)) F ≠ 0 := by
  obtain ⟨c,hc⟩ := open_linear k (sevenJets_bijective (v := d ∘ w) hw hd).2 hF
  rw [sevenJets_coefficients] at hc
  let P := (degreeLTEquiv k 14).symm c
  refine ⟨P.val,?_,hc⟩
  by_cases he : P.val = 0
  · simp [he]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr (mem_degreeLT.mp P.property))

end Septic
