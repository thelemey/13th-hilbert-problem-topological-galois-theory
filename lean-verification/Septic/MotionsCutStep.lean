import Septic.MotionsSpecializeChart
import Septic.MotionsRelativePlace
import Septic.MotionsCutBasis

/-! Записка 61. §6. Один шаг сечения над полем корней. Получение нового многочлена, обе оценки и совместимое действие. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

set_option maxHeartbeats 1500000 in
theorem cut_step [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (he : (⊤ : IntermediateField k E).FG)
    {p : Fin m → L} (hp : IsTranscendenceBasis k p)
    (hm : P.Monic) (hc : P.coeff 0 = 0)
    (hj : values (algebraMap L E ∘ x) P j ≠ values (algebraMap L E ∘ x) P i)
    (hg : adjoin L (Set.range P.coeff) = ⊤)
    (hρ : ∀ s l, ρ s (algebraMap L E l) = algebraMap L E (σ s l))
    (hf : ∀ s, P.map (ρ s).toRingEquiv.toRingHom = P)
    {a b : E} (ha : a ∈ adjoin k (Set.range (normed (values (algebraMap L E ∘ x) P) i j)))
    (hb : b ∈ adjoin k (Set.range (normed (values (algebraMap L E ∘ x) P) i j)))
    (ha' : ∀ s, ρ s a = a) (hb' : ∀ s, ρ s b = b)
    (ht : Transcendental L a) (hi : AlgebraicIndependent k ![a,b]) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra L R)
      (_ : IsScalarTower k L R) (τ : G →* (R ≃ₐ[k] R)) (Q : R[X]),
      Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap L R l) = algebraMap L R (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧
      values (algebraMap L R ∘ x) Q j ≠ values (algebraMap L R ∘ x) Q i ∧
      affRank k (values (algebraMap L R ∘ x) Q) i j <
        affRank k (values (algebraMap L E ∘ x) P) i j ∧
      Algebra.trdeg L E ≤ Algebra.trdeg L (adjoin L (Set.range Q.coeff)) + 1 := by
  obtain ⟨S,_,hs,hs',hv⟩ := cut_basis ht hg
  let δ := values (algebraMap L E ∘ x) P j - values (algebraMap L E ∘ x) P i
  obtain ⟨V,_,_,_,τ,w,u,z,hk',hl,hr,hτ,hw,hw',hn,h0⟩ :=
    relative_place hk he ((finite_coefficients P).insert δ) hp hi hv ha' hb'
  obtain ⟨Q,hq,hd,hq0,hQ⟩ := specialize_poly (V:=V) hm hc (fun l => by
    obtain ⟨r,hu,_⟩ := hr _ (Or.inr (Set.mem_range_self l))
    exact ⟨r,hu⟩)
  obtain ⟨r,hr',hr0⟩ := hr δ (Or.inl rfl)
  let D := adjoin k (Set.range (normed (values (algebraMap L E ∘ x) P) i j))
  have hm' : algebraMap k E z - (a + algebraMap k E u * b) ∈ D :=
    sub_mem (D.algebraMap_mem _) (add_mem ha (mul_mem (D.algebraMap_mem _) hb))
  obtain ⟨hj',hrk⟩ := specialize_chart hd hQ hk' hl hm' hn h0 (hr0 (sub_ne_zero.mpr hj)) hr'
  refine ⟨Resid V,inferInstance,_,_,inferInstance,τ,Q,hq,hd,hq0,?_,specialize_fixed hQ hτ hf,
    hj',hrk,specialize_dimension hs hs' hQ hw hw'⟩
  intro s l
  have hh := hτ s (hl l)
  rw [hρ] at hh
  exact hh.unique (hl _)

end Septic.Motions
