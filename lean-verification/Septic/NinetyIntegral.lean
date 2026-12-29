import Septic.NinetyDegree
import Septic.CurveModel

/-! Записка 52. Целость корней над прямой одного корня и спуск полиномиальных выражений. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

open scoped IntermediateField.algebraAdjoinAdjoin

abbrev line (k : Type) [Field k] [Algebra k M] (x : M) :=
  Algebra.adjoin k ({x} : Set M)

theorem integral_root (he : f (algebraMap k M l) y = f (algebraMap k M l) x) :
    IsIntegral (line k x) y := by
  let R := line k x
  let t : R := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let u := algebraMap k R l
  let d : R := t^4*(t-1)^2*(t-u)
  let p : R[X] := X^4*(X-C 1)^2*(X-C u)-C d
  refine ⟨p,?_,?_⟩
  · have hm := (((monic_X (R:=R)).pow 4).mul ((monic_X_sub_C 1).pow 2)).mul (monic_X_sub_C u)
    apply hm.sub_of_left
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree hm.ne_zero]
    have hn : (X^4*(X-C 1)^2*(X-C u) : R[X]).natDegree = 7 := by
      have ha := (monic_X (R:=R)).pow 4
      have hb := (monic_X_sub_C (1:R)).pow 2
      rw [natDegree_mul (ha.mul hb).ne_zero (monic_X_sub_C u).ne_zero,
        natDegree_mul ha.ne_zero hb.ne_zero,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,
        natDegree_X_sub_C]
    rw [hn]
    norm_num
  change aeval y p = 0
  simp only [p,aeval_X,aeval_C,map_mul,map_sub,map_pow,map_one]
  exact sub_eq_zero.mpr he

theorem on_line (hx : Transcendental k x) (hi : IsIntegral (line k x) y)
    (hy : y ∈ k⟮x⟯) : ∃ P : k[X], aeval x P = y := by
  let R := line k x
  letI : IsIntegrallyClosed R := integrallyClosed_line hx
  let t : k⟮x⟯ := ⟨y,hy⟩
  let j := IsScalarTower.toAlgHom R k⟮x⟯ M
  have ht : IsIntegral R t := (isIntegral_algHom_iff j j.injective).mp hi
  obtain ⟨u,hu⟩ := (isIntegrallyClosed_iff k⟮x⟯).mp (inferInstance : IsIntegrallyClosed R) ht
  have hh : y ∈ Algebra.adjoin k ({x} : Set M) := by
    have hu' : (u : M) = y := congrArg (fun z : k⟮x⟯ => (z : M)) hu
    exact hu' ▸ u.property
  rwa [Algebra.adjoin_singleton_eq_range_aeval] at hh

end Septic.Ninety
