import Septic.CostCoordinateCut

/-! Записка 60. §4. Идеал полного пересечения есть продолжение простого идеала координатной плоскости. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}

noncomputable def vieta (k : Type) [Field k] (n : ℕ) :
    RootRing k n ≃ₐ[k] SymRing k n :=
  esymmAlgEquiv (Fin n) k (Fintype.card_fin n)

theorem vieta_X (k : Type) [Field k] (i : Fin n) :
    (vieta k n (X i)).val = esymm (Fin n) k (i.val+1) := by
  rw [vieta,esymmAlgEquiv_apply,esymmAlgHom_apply,aeval_X]

noncomputable def coefficientCut (k : Type) [Field k] (m r : ℕ) :
    SymRing k (m+r) →ₐ[k] RootRing k r :=
  (dropHead k m r).comp (vieta k (m+r)).symm.toAlgHom

theorem coefficient_vieta (p : RootRing k (m+r)) :
    coefficientCut k m r (vieta k (m+r) p) = dropHead k m r p := by
  simp [coefficientCut]

def coneIdeal (k : Type) [Field k] (m r : ℕ) : Ideal (RootRing k (m+r)) :=
  Ideal.span (Set.range fun i : Fin m => esymm (Fin (m+r)) k (i.val+1))

theorem cone_extended (k : Type) [Field k] (m r : ℕ) :
    coneIdeal k m r = Ideal.map (algebraMap (SymRing k (m+r)) (RootRing k (m+r)))
      (RingHom.ker (coefficientCut k m r)) := by
  let e := vieta k (m+r)
  let J := RingHom.ker (coefficientCut k m r)
  have he : Ideal.comap e J = RingHom.ker (dropHead k m r) := by
    ext p
    change coefficientCut k m r (vieta k (m+r) p) = 0 ↔ dropHead k m r p = 0
    rw [coefficient_vieta]
  have hj : J = Ideal.map e (RingHom.ker (dropHead k m r)) := by
    rw [← he,Ideal.map_comap_of_surjective e e.surjective]
  unfold J at hj
  rw [hj,drop_kernel,Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp]
  unfold coneIdeal
  congr 2
  funext i
  exact (vieta_X k (i.castAdd r)).symm

theorem cone_dominates {P : Ideal (RootRing k (m+r))}
    (hp : P ∈ (coneIdeal k m r).minimalPrimes) :
    P.under (SymRing k (m+r)) = RingHom.ker (coefficientCut k m r) := by
  rw [cone_extended] at hp
  haveI := RingHom.ker_isPrime (coefficientCut k m r)
  exact vieta_dominates _ hp

end Septic.Cost
