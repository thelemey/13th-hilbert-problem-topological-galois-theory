import Septic.MotionsKeepRoots

/-! Записка 61. §6. Специализация монической подстановки и её значений. -/
namespace Septic.Motions
open IntermediateField Polynomial IsLocalRing Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {V : ValuationSubring E} {Q : (Resid V)[X]} {n : ℕ} {x : Fin n → L} {i j : Fin n}

theorem specialize_poly (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hr : ∀ i, ∃ z, Reduces V (P.coeff i) z) :
    ∃ Q : (Resid V)[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
      ∀ i, Reduces V (P.coeff i) (Q.coeff i) := by
  have hh : P ∈ lifts V.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨_,u,hu,_⟩ := hr i
    exact ⟨u,hu⟩
  obtain ⟨U,hu⟩ := (lifts_iff_set_range _).mp hh
  have hm' := (show Function.Injective V.subtype from Subtype.val_injective).monic_map_iff.mpr
    (show (U.map V.subtype).Monic from hu.symm ▸ hm)
  let q : (Resid V)[X] := U.map (IsLocalRing.residue V)
  have he (i : ℕ) : Reduces V (P.coeff i) (q.coeff i) := by
    unfold q
    rw [← hu,coeff_map,coeff_map]
    exact ⟨U.coeff i,rfl,rfl⟩
  refine ⟨q,hm'.map _,?_,(he 0).unique (hc.symm ▸ Reduces.zero V),he⟩
  rw [← hu,hm'.natDegree_map]
  exact (hm'.natDegree_map V.subtype).symm

theorem specialize_value (hd : Q.natDegree = P.natDegree)
    (hr : ∀ i, Reduces V (P.coeff i) (Q.coeff i)) {a : E} {b : Resid V}
    (ha : Reduces V a b) : Reduces V (eval a P) (eval b Q) := by
  rw [eval_eq_sum_range,eval_eq_sum_range,hd]
  exact Reduces.sum _ fun i => (hr i).mul (ha.pow i)

theorem specialize_fixed [Algebra k (Resid V)] {τ : G →* (Resid V ≃ₐ[k] Resid V)}
    (hr : ∀ i, Reduces V (P.coeff i) (Q.coeff i))
    (hτ : ∀ s {a b}, Reduces V a b → Reduces V (ρ s a) (τ s b))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P) (s : G) :
    Q.map (τ s).toRingEquiv.toRingHom = Q := by
  ext i
  rw [coeff_map]
  have he : ρ s (P.coeff i) = P.coeff i := by
    have hh := congrArg (fun p : E[X] => p.coeff i) (hf s)
    simp only [coeff_map] at hh
    exact hh
  have hh := hτ s (hr i)
  rw [he] at hh
  exact hh.unique (hr i)

end Septic.Motions
