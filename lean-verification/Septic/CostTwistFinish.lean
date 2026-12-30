import Septic.CostTwistDescent

/-! Записка 60. §4. Верхняя оценка через плотное семейство сечений над полем коэффициентов и замкнутую точку. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {V : ValuationSubring M}
variable {d : ℕ} {E : IntermediateField k M}
variable [CharZero M] [IsAlgClosed M]

variable [CharZero k]
open scoped Nat

theorem twisted_family_descent (hi : AlgebraicIndependent k x) (hd : 0 < d)
    (hm : 0 < m) (hn : n = m + (d+1))
    {P : MvPolynomial (Fin n × Fin (m+1)) M} (hP : P ≠ 0) :
    ∃ B : Fin n × Fin (m+1) → M, MvPolynomial.eval B P ≠ 0 ∧
      (∀ u, B u ∈ unorderedField k x) ∧ StandardPlaces (d+1) (twisted x B) ∧
      ∃ (t : Fin (m+1) → M) (E : IntermediateField k M), PlaneSol (twisted x B) t ∧
        E = (adjoin (unorderedField k x) (Set.range t)).restrictScalars k ∧
        0 < extensionDegree (unorderedField k x) E ∧
        extensionDegree (unorderedField k x) E ≤ m ! ∧ Descends E x d := by
  have h : m+1 ≤ n := by omega
  obtain ⟨b,hb⟩ := family_dense hi h hP
  have hs : StandardPlaces (d+1) (twisted x (planeFamily x h b)) :=
    fun e => family_place hi e (by omega) h b
  exact ⟨_,hb,family_defined x h b,hs,
    twisted_point_descent hi.injective (family_defined x h b) hd hm hn hs⟩

theorem geometric_upper (hi : AlgebraicIndependent k x) (hd : 1 ≤ d) (hu : d ≤ n-2) :
    minimum k x d ≤ (n-d-1) ! := by
  let m := n-d-1
  have hn : n = m + (d+1) := by unfold m;omega
  obtain ⟨_,_,_,_,_,E,_,he,hp,hb,hs⟩ := twisted_family_descent hi hd
    (show 0 < m by omega) hn (P:=1) one_ne_zero
  have hf : unorderedField k x ≤ E := by
    rw [he]
    intro a ha
    exact (adjoin (unorderedField k x) _).algebraMap_mem (⟨a,ha⟩ : unorderedField k x)
  exact (Nat.sInf_le (show extensionDegree (unorderedField k x) E ∈ degrees k x d from
    ⟨hp,E,hf,rfl,hs⟩)).trans hb

end Septic.Cost
