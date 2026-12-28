import Septic.NormSlots

/-! Записка 48, теорема 3. Таблица и единственность выбора
ранга один без предположения о размерности пересечения. -/
namespace Septic
open IntermediateField Finset
open scoped IntermediateField
variable {k E M Ω : Type} [Field k] [Field E] [Field M] [Field Ω]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [IsGalois E M] [CharZero E] [CharZero M]
    [Algebra M Ω] [Algebra E Ω] [Algebra k Ω]
    [IsScalarTower E M Ω] [IsScalarTower k M Ω] [IsAlgClosure M Ω] [IsAlgClosed Ω] [CharZero Ω]
    {x : Label → M} (π : A7 ≃* (M ≃ₐ[E] M)) (hx : PermutesSeven π x)
    (hi : Function.Injective x) (σ : Label ↪ (E⟮x 0⟯ →ₐ[E] M))
    (hσ : slots σ (rootAt E (x 0)) = x)

omit [IsAlgClosed Ω] in
theorem HighSquare.unique_one {v : Label → Ω} (h : HighSquare k v)
    (hs : NoShortVector (logSpan k v)) (ho : crossRank k v = 1)
    {w : Label → Ω} (he : ∀ i, w i^2 = v i^2) (hw : crossRank k w = 1) :
    SameSignClass w v := by
  obtain ⟨S,hc,hr⟩ := small_pattern he
  have h1 := (hr.rank k).symm.trans hw
  rw [h.from_one hs ho hc] at h1
  have hm : S.card = 0 := by
    by_contra hn
    rw [if_neg hn] at h1
    split at h1 <;> norm_num at h1
  rwa [card_eq_zero.mp hm,switch_empty] at hr

include hx hi hσ in
theorem sixty_four (ht : Algebra.trdeg k E = 3)
    {z : E⟮x 0⟯} (hz : z ≠ 0) (hj : Function.Injective (slots σ z))
    (hr : crossRank k (slots σ z) = 3)
    {v : Label → Ω} (he : ∀ i, v i^2 = algebraMap M Ω (slots σ z i)) :
    SignTable k v ∧
    (crossRank k v ≠ 3 → ∃ h : E⟮x 0⟯, h^2 = normRatio E z) ∧
    (crossRank k v = 1 →
      (∃ (h : E⟮x 0⟯) (c : Ω), h^2 = normRatio E z ∧ c ≠ 0 ∧
        ∀ i, v i = c * algebraMap M Ω (slots σ h i)) ∧
      (∀ w : Label → Ω, (∀ i, w i^2 = algebraMap M Ω (slots σ z i)) →
        crossRank k w = 1 → SameSignClass w v) ∧
      ∀ S : Finset Label, S.card ≤ 3 →
        crossRank k (switchSigns S v) =
          if S.card = 0 then 1 else if S.card = 1 then 2 else 3) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  letI : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
  have hm : Algebra.trdeg k M = 3 := trdeg_algebraic_three ht
  have hv := high_of_root σ hz hj hr hm he
  let j := IsScalarTower.toAlgHom k M Ω
  have ha (h : E⟮x 0⟯) : Aligned k (slots σ h) :=
    fun g => ⟨(π g).restrictScalars k,fun i => (slots_permute π hx σ hσ h g i).symm⟩
  have hn := norm_choice π hx hi σ hσ he hv
  refine ⟨?_,hn,fun ho => ?_⟩
  · by_cases hh : ∀ S : Finset Label, S.card ≤ 3 → crossRank k (switchSigns S v) = 3
    · exact Or.inl (hv.row_one hh)
    push Not at hh
    obtain ⟨S,_,hS⟩ := hh
    obtain ⟨h,hf⟩ := norm_choice π hx hi σ hσ
      (fun i => (switch_square S v i).trans (he i)) (hv.change S) hS
    obtain ⟨hu,c,hc,hc'⟩ := align_root σ hz hj hr hm hf he
    exact (((ha h).counts hu).scale j hc).transfer hv.nonzero hc'
  · obtain ⟨h,hf⟩ := hn (by rw [ho];norm_num)
    obtain ⟨hu,c,hc,hc'⟩ := align_root σ hz hj hr hm hf he
    obtain ⟨a,ha',he'⟩ := (ha h).recover hu j hc hc' ho
    have hs : SquareMotion k v := relabel_square
      (fun g => ⟨(π g).restrictScalars k,slots_permute π hx σ hσ z g⟩) he
    have hw := hs.axes.no_short hv.dimension
    exact ⟨⟨h,a,hf,ha',he'⟩,fun w h₁ => hv.unique_one hw ho (fun i => (h₁ i).trans (he i).symm),
      fun _ hc => hv.from_one hw ho hc⟩

end Septic
