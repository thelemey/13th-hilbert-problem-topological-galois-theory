import Septic.CostOpenTest
import Septic.CostConeMoments

/-! Записка 60. §4. Свободное множество непусто на каждой неприводимой компоненте конуса. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}
variable {P : Ideal (RootRing k (m+r))}
open Finset
variable {M : Type} [Field M] [Algebra k M]

theorem free_witness [CharZero k] (hm : 0 < m) (hr : 2 ≤ r) :
    freeTest (X : Fin (m+r) → RootRing k (m+r)) ∉ coneIdeal k m r := by
  let R := RootRing k (m+r)
  let F := FractionRing R
  let K := AlgebraicClosure F
  have ha := (MvPolynomial.algebraicIndependent_X (Fin (m+r)) k).map'
    (f:=IsScalarTower.toAlgHom k R F) (IsFractionRing.injective R F)
  let x : Fin (m+r) → K := fun i => algebraMap F K (algebraMap R F (X i))
  have hi : AlgebraicIndependent k x := ha.map' (f:=IsScalarTower.toAlgHom k F K)
    (algebraMap F K).injective
  let e : Fin m ⊕ Fin r ≃ Fin (m+r) := finSumFinEquiv
  obtain ⟨⟨t,ht⟩,_⟩ := count_solutions hi e (by omega)
  have he := (test_iff _).mpr ⟨ht.distinct hi e hm (by omega),ht.free hi e hr⟩
  intro h
  have hh := (cone_moments (k:=k) (r:=r) _).mpr ht.2 h
  rw [RingHom.mem_ker,test_eval] at hh
  exact he hh

theorem symmetric_vanishing (hp : P ∈ (coneIdeal k m r).minimalPrimes)
    {p : RootRing k (m+r)} (hs : p.IsSymmetric) (h : p ∈ P) : p ∈ coneIdeal k m r := by
  let a : SymRing k (m+r) := ⟨p,hs⟩
  have he : a ∈ P.under (SymRing k (m+r)) := h
  rw [cone_dominates hp] at he
  rw [cone_extended]
  exact Ideal.mem_map_of_mem (algebraMap (SymRing k (m+r)) (RootRing k (m+r))) he

theorem free_dense [CharZero k] (hp : P ∈ (coneIdeal k m r).minimalPrimes)
    (hm : 0 < m) (hr : 2 ≤ r) :
    freeTest (X : Fin (m+r) → RootRing k (m+r)) ∉ P :=
  fun h => free_witness hm hr (symmetric_vanishing hp (test_symmetric k _) h)

theorem free_at_generic [CharZero k] (hp : P ∈ (coneIdeal k m r).minimalPrimes)
    (hm : 0 < m) (hr : 2 ≤ r) {x : Fin (m+r) → M} (hx : RingHom.ker (aeval x) = P) :
    Function.Injective x ∧ (∀ i, x i ≠ 0) ∧ invSum x ≠ 0 ∧
      ∀ (e : Equiv.Perm (Fin (m+r))) (c : M), (∀ i, c*x i = x (e i)) → c = 1 ∧ e = 1 := by
  have ht := free_dense hp hm hr
  rw [← hx,RingHom.mem_ker,test_eval] at ht
  obtain ⟨hi,hn,hs⟩ := (test_iff x).mp ht
  exact ⟨hi,hn,hs,fun _ _ => scalar_free hi hs⟩

end Septic.Cost
