import Septic.CurveIndexOrbitAdjoin
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.BigOperators

/-! Записка 04. §4. Удаление присоединённого корня над произвольным кольцом коэффициентов. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k R K ι : Type} [Field k] [CommRing R] [Algebra k R] [CommRing K] [IsDomain K]
    {φ : R →+* K} {A : Subalgebra k R} {x : R} {y : ι → K}
variable {t : ι → R} {I : Finset ι} {i : ι}

def Descends (A : Subalgebra k R) (t : ι → R) (I : Finset ι) :=
  (∏ i ∈ I, (X-C (t i))) ∈ lifts (algebraMap A R)

theorem Descends.equation [Nontrivial R] (h : Descends A t I) (hi : i ∈ I) :
    ∃ p : A[X], p.Monic ∧ aeval (t i) p = 0 ∧ p.natDegree = I.card := by
  obtain ⟨p,hp,hd,hm⟩ := lifts_and_natDegree_eq_and_monic h (monic_prod_X_sub_C t I)
  rw [natDegree_finset_prod_X_sub_C_eq_card] at hd
  refine ⟨p,hm,?_,hd⟩
  rw [aeval_def,eval₂_eq_eval_map,hp,eval_prod]
  exact prod_eq_zero hi (by simp)

theorem Descends.enlarge {B : Subalgebra k R} (h : Descends A t I) (hl : A ≤ B) :
    Descends B t I := by
  obtain ⟨p,hp⟩ := h
  let f := (Subalgebra.inclusion hl).toRingHom
  refine ⟨p.map f,?_⟩
  change (p.map f).map (algebraMap B R) = _
  rw [Polynomial.map_map]
  exact hp

theorem Descends.remove [DecidableEq ι] (h : Descends A t (insert i I)) (hi : i ∉ I)
    (hx : t i ∈ A) : Descends A t I := by
  obtain ⟨p,hp⟩ := h
  let a : A := ⟨t i,hx⟩
  change p.map (algebraMap A R) = ∏ j ∈ insert i I, (X-C (t j)) at hp
  refine ⟨p /ₘ (X-C a),?_⟩
  change (p /ₘ (X-C a)).map (algebraMap A R) = _
  rw [map_divByMonic _ (monic_X_sub_C _),hp,prod_insert hi,Polynomial.map_sub,map_X,map_C]
  exact mul_divByMonic_cancel_left _ (monic_X_sub_C (t i))

end Septic.CurveIndex
