import Septic.MotionsCycle

/-! Записка 61. §6. В случае равенства при каждом сечении обе размерности падают ровно на единицу. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

theorem exact_decrement {a b r : ℕ} {u v : Cardinal}
    (h : (a : Cardinal) = u + r) (ha : b < a) (hv : u ≤ v + 1) (hb : v + r ≤ b) :
    b + 1 = a ∧ u = v + 1 ∧ (b : Cardinal) = v + r := by
  have ht : (b : Cardinal) + 1 ≤ a := by exact_mod_cast ha
  have hh : (a : Cardinal) ≤ (v + r) + 1 := by rw [h,add_right_comm v];exact add_le_add hv le_rfl
  have he := le_antisymm ht (hh.trans (add_le_add hb le_rfl))
  have hi := le_antisymm hh ((add_le_add hb le_rfl).trans ht)
  have hc : u + r = (v + 1) + r := by rw [← h,hi,add_right_comm]
  exact ⟨by exact_mod_cast he,
    (add_le_add_iff_of_lt_aleph0 (nat_lt_aleph0 r)).mp hc.le |>.antisymm
      ((add_le_add_iff_of_lt_aleph0 (nat_lt_aleph0 r)).mp hc.ge),
    le_antisymm ((add_le_add_iff_of_lt_aleph0 one_lt_aleph0).mp (ht.trans hh)) hb⟩

set_option maxHeartbeats 1000000 in
theorem Family.exact_cycle [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (hL : (⊤ : IntermediateField k L).FG)
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hs : ∀ g l, ∃ u, σ g (x l) = x u)
    (hp : 0 < P.natDegree) (hl : P.natDegree+1 < n)
    (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤)
    (hρ : ∀ s l, ρ s (algebraMap L E l) = algebraMap L E (σ s l))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P)
    (hsharp : (affRank k (values (algebraMap L E ∘ x) P) i j : Cardinal) =
      Algebra.trdeg L E + (min m (n-1-P.natDegree) : ℕ))
    (he : ¬ Algebra.IsAlgebraic L E) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra L R)
      (_ : IsScalarTower k L R) (τ : G →* (R ≃ₐ[k] R)) (Q : R[X]),
      Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap L R l) = algebraMap L R (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧
      adjoin L (Set.range Q.coeff) = ⊤ ∧
      values (algebraMap L R ∘ x) Q j ≠ values (algebraMap L R ∘ x) Q i ∧
      affRank k (values (algebraMap L R ∘ x) Q) i j + 1 =
        affRank k (values (algebraMap L E ∘ x) P) i j ∧
      Algebra.trdeg L E = Algebra.trdeg L R + 1 ∧
      (affRank k (values (algebraMap L R ∘ x) Q) i j : Cardinal) =
        Algebra.trdeg L R + (min m (n-1-Q.natDegree) : ℕ) := by
  obtain ⟨R,_,_,_,_,τ,Q,hq,hd,hq0,hτ,hQ,hg',hj',hr,ht⟩ :=
    h.cycle hk hL hi hx hs hp hl hm hc hj hg hρ hf he
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  refine ⟨R,inferInstance,_,_,inferInstance,τ,Q,hq,hd,hq0,hτ,hQ,hg',hj',?_⟩
  have hh := h.coefficient_bound hi hx (hd.symm ▸ hp) (by omega) hq hq0 hj' hg'
  rw [hd] at hh ⊢
  exact exact_decrement hsharp hr ht hh

end Septic.Motions
