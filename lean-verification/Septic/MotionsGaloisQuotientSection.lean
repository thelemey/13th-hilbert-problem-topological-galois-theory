import Septic.MotionsFixedDescent
import Septic.MotionsQuotientSection

/-! Записка 61. §6. Спуск Галуа для доказательства через полный прообраз на проективном факторе. -/
namespace Septic.Motions
open IntermediateField Polynomial Module Cardinal
open scoped Classical IntermediateField
variable {k K L M G : Type} [Field k] [Field K] [Field L] [Field M] [Group G]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {n m d : ℕ} {x : Fin n → L} {f : K[X]}

set_option maxHeartbeats 1500000 in
theorem Family.galois_quotient_section [CharZero k] [IsAlgClosed k] [Algebra ℚ k]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional (adjoin k (Set.range (parameters f m))) K]
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, aeval (x i) f = 0)
    (α : G ≃* (L ≃ₐ[K] L)) (hd : 0 < d) (hl : d+1 < n) (hr : n-1-d ≤ m) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower k K M) (_ : IsScalarTower K L M) (_ : FiniteDimensional L M),
    ∃ D : IntermediateField K M,
      FiniteDimensional K D ∧ finrank K D = finrank L M ∧ MeetInBase K L D M ∧
      adjoin D (Set.range (algebraMap L M)) = ⊤ ∧ IsGalois D M ∧
      (∃ π : G ≃* (M ≃ₐ[D] M), ∀ g z, π g (algebraMap L M z) = algebraMap L M (α g z)) ∧
      ∃ Q : D[X], Q.Monic ∧ Q.natDegree = d ∧ Q.coeff 0 = 0 ∧
        adjoin L (Set.range (Q.map (algebraMap D M)).coeff) = ⊤ ∧
        let y := fun l => aeval (algebraMap L M (x l)) Q
        (∃ i j, y j ≠ y i) ∧ ∀ i j, y j ≠ y i → affRank k y i j = n-1-d := by
  letI : Finite G := Finite.of_equiv _ α.symm.toEquiv
  obtain ⟨σ,hσ,hs⟩ := h.base_action hi hx α
  have hh : ∀ i, eval (x i) (f.map (algebraMap K L)) = 0 := by
    intro i;rw [eval_map_algebraMap,hx]
  obtain ⟨M,_,_,_,_,τ,P,hfin,hm,hp,hc,hτ,hP,hg,hy,hrk⟩ :=
    (h.lift (A:=L)).quotient_section hk (galois_fg (f:=f) (m:=m)) hi hh hs hd hl hr
  letI : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k L M,IsScalarTower.algebraMap_apply k K L]
    rfl
  have ht (s : G) (l : L) : τ s (algebraMap L M l) = algebraMap L M (α s l) := by
    rw [hτ,hσ]
  obtain ⟨D,hD,hf,hmeet,hgen,hgal,hπ,Q,hq,hq',hq0,he⟩ :=
    fixed_descent α τ ht hm hc (by omega) hP
  refine ⟨M,inferInstance,_,_,_,inferInstance,inferInstance,hfin,D,hD,hf,hmeet,hgen,hgal,hπ,Q,
    hq,hq'.trans hp,hq0,by rw [he];exact hg,?_⟩
  have he' : (fun l => aeval (algebraMap L M (x l)) Q) = values (algebraMap L M ∘ x) P := by
    funext l;rw [values,← he,eval_map_algebraMap];rfl
  rw [← he'] at hy hrk
  exact ⟨hy,hrk⟩

end Septic.Motions
