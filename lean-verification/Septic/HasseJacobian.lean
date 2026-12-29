import Septic.HamiltonPoints
import Mathlib.RingTheory.Polynomial.Basic

/-! Записка 55. §2. Линеаризация уравнения на коэффициенты упорядоченных корней. Целевая размерность равна семи. -/
namespace Septic.HasseWitt
open Finset Polynomial Module
open scoped Classical
variable {k : Type} [Field k] {u : Label → k} {a b : k} {p : k[X]}
    {i j : Label} {v : k × (Label → k)}

noncomputable def deleted (u : Label → k) (i : Label) : k[X] :=
  ∏ j ∈ univ.erase i, (X-C (u j))

noncomputable def jacobian (p : k[X]) (u : Label → k) :
    (k × (Label → k)) →ₗ[k] k[X] where
  toFun v := v.1 • p + ∑ i, v.2 i • deleted u i
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib];abel
  map_smul' c v := by
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_add,smul_sum,
      smul_smul,smul_eq_mul]

theorem jacobian_apply (p : k[X]) (u : Label → k) (v : k × (Label → k)) :
    jacobian p u v = v.1 • p + ∑ i, v.2 i • deleted u i := rfl

theorem deleted_monic (u : Label → k) (i : Label) : (deleted u i).Monic :=
  monic_prod_X_sub_C u _

theorem deleted_degree (u : Label → k) (i : Label) : (deleted u i).natDegree = 6 := by
  simp [deleted,Label]

theorem jacobian_range (u : Label → k) (hp : p.natDegree ≤ 6) :
    LinearMap.range (jacobian p u) ≤ degreeLT k 7 := by
  have hh (q : k[X]) (hq : q.natDegree ≤ 6) : q ∈ degreeLT k 7 :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq))
  rintro _ ⟨v,rfl⟩
  rw [jacobian_apply]
  exact (degreeLT k 7).add_mem ((degreeLT k 7).smul_mem _ (hh p hp))
    ((degreeLT k 7).sum_mem fun i _ => (degreeLT k 7).smul_mem _ (hh _ (deleted_degree u i).le))

theorem jacobian_rank (u : Label → k) (hp : p.natDegree ≤ 6)
    (l : (k × (Label → k)) →ₗ[k] k)
    (hl : ∀ v, jacobian p u v = 0 → l v = 0 → v = 0) :
    finrank k (LinearMap.range (jacobian p u)) = 7 ∧
    finrank k (LinearMap.ker (jacobian p u)) = 1 := by
  let J := jacobian p u
  let L := l.domRestrict (LinearMap.ker J)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    exact Subtype.ext (hl v (LinearMap.mem_ker.mp v.property) hv)
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hk
  let f := (degreeLTEquiv k 7).toLinearMap.comp (Submodule.inclusion (jacobian_range u hp))
  have hr := LinearMap.finrank_le_finrank_of_injective (f:=f)
    ((degreeLTEquiv k 7).injective.comp (Submodule.inclusion_injective _))
  rw [finrank_pi,Fintype.card_fin] at hr
  have hh := J.finrank_range_add_finrank_ker
  rw [finrank_prod,Module.finrank_self,finrank_pi,show Fintype.card Label = 7 from rfl] at hh
  change finrank k (LinearMap.range J) = 7 ∧ finrank k (LinearMap.ker J) = 1
  change finrank k (LinearMap.range J) ≤ 7 at hr
  omega

end Septic.HasseWitt
