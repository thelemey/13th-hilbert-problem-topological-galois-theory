import Septic.ConstantBlocks
import Septic.CurveLower

/-! Записка 49, §7. Степень отображения на постоянную
кривую больше единицы. Вклад независимых форм этой кривой
прибавляется к четырнадцати. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {p q : M} {D : IntermediateField k M} [CharZero k] [IsAlgClosed k] [IsAlgClosed M]

set_option synthInstance.maxHeartbeats 150000 in
theorem contribution (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG) :
    let F := pairBase k p q
    let L := adjoin F (D : Set M)
    ∀ (a b : F), (a:M) = p → (b:M) = q → a ≠ 0 → a ≠ 1728 → b ≠ 0 → b ≠ 1728 →
    ∀ (P : Label → Points (model a) M) (Q : Label → Points (model b) M),
      Generates (fourteen P Q) →
    ∀ K : IntermediateField F M, K.FG → pointField (fourteen P Q) ≤ K → L ≤ K →
      CurveField F K ∧ CurveField F L ∧ L < K ∧
      ∀ (d : Derivation F L L) (z : L), Transcendental F z → d z = 1 →
      ∀ (n : ℕ) (c : Fin n → L), (∀ j, RegularForm d (c j)) → LinearIndependent F c →
        14 + n ≤ gapGenus F K := by
  intro F L a b ha hb ha₀ ha₁ hb₀ hb₁ P Q hg K hfg hdK hl
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure k⟮p,q⟯ M).isAlgClosed
  have hc : CurveField k D := ⟨top_fg hD,hd⟩
  obtain ⟨d₀,hd₀⟩ := hc.derivation
  obtain ⟨u,hu,_⟩ := moving_transcendental hd₀
  have hu' : Transcendental k (u:M) := fun h =>
    hu ((isAlgebraic_algHom_iff D.val D.val.injective).mp h)
  have hL := constant_join hi hi' hm hD u.property hu'
  obtain ⟨_,ht,hf⟩ := pair_fiber hi hm
  have hK := (fourteen_genus ht hf ha₀ ha₁ hb₀ hb₁ hg K hfg hdK).1
  have hr := two_blocks hi hi' hm hd hD a b ha hb
  refine ⟨hK,hL,lt_of_le_not_ge hl ?_,?_⟩
  · intro hn
    let X := fourteen P Q
    have hh : pointField X ≤ L := hdK.trans hn
    have hv := orbit_moves hf hg (.inl 0) (model_doubles ht hf ha₀ ha₁).1
    exact hr (.inl 0) (X (.inl 0)) (hh (subset_adjoin F _ (Or.inl ⟨.inl 0,rfl⟩)))
      (hh (subset_adjoin F _ (Or.inr ⟨.inl 0,rfl⟩))) hv
  · intro d z hz hdz n c hreg hind
    have hw (i) : ∃ t : F, t ≠ 0 ∧ t ≠ 1728 ∧ models (model a) (model b) i = model t := by
      rcases i with _|_
      · exact ⟨a,ha₀,ha₁,rfl⟩
      · exact ⟨b,hb₀,hb₁,rfl⟩
    have hh := add_forms ht hf hL hw hr hg hK hdK hl hz hdz hreg hind
    simpa [Label,Fintype.card_sum] using hh

end Septic.ConstantCurve
