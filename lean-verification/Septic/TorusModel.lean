import Septic.TorusFunctions

/-! Записка 57. §3. Явное расщепление модели над Ω и изоморфизм с алгеброй Pₙ после расширения до E. -/
namespace Septic.Torus
open Finset Module
open scoped Classical TensorProduct
variable {B C Ω : Type} [Field B] [Field C] [Field Ω] [Algebra B C] [Algebra B Ω]
    [Algebra C Ω] [IsScalarTower B C Ω] {ι : Type} [Fintype ι] {n : ℕ}
variable {y w : Fin n → Ω}

theorem model_rank (C : Type) [Field C] [Algebra B C] (R : Type) [CommRing R] [Algebra B R] :
    finrank C (C ⊗[B] R) = finrank B R := finrank_baseChange

theorem model_split [CharZero Ω] (hh : ∀ i, ∃ a : B, w i ^ 2 = algebraMap B Ω a)
    (hn : ∀ i, w i ≠ 0) : Function.Bijective (combine Ω (model B w)) := by
  obtain ⟨hd,hs⟩ := model_size hh
  let R := model B w
  let f := combine Ω R
  have ht : Function.Surjective f := by
    apply finite_interpolation
    intro b c h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    let a : R := ⟨_,coordinate_mem B w i⟩
    refine ⟨(1:Ω) ⊗ₜ[B] a,fun he => hi ?_⟩
    change combine Ω R _ b = combine Ω R _ c at he
    rw [combine_tmul,combine_tmul,map_one,one_mul,one_mul] at he
    exact signed_injective _ (hn i) he
  have hl : finrank Ω (Ω ⊗[B] R) ≤ finrank Ω (Bits n → Ω) := by
    rw [model_rank,finrank_pi,bits_card]
    exact hs
  have hr := f.toLinearMap.finrank_range_le
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from ht),
    finrank_top] at hr
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap)
    (hl.antisymm hr)).mpr ht,ht⟩

theorem model_equivalence (hh : ∀ i, ∃ a : B, w i ^ 2 = algebraMap B Ω a)
    (c : Fin n → C) (hc : ∀ i, algebraMap C Ω (c i) * w i = y i)
    {p : Polynomial C} (hp : p.map (algebraMap C Ω) = poly y) (hi : Function.Injective (wave y)) :
    ∃ e : C ⊗[B] (model B w) ≃ₐ[C] AdjoinRoot p,
      ∀ a, sample (z:=wave y) hp (e a) = combine C (model B w) a := by
  obtain ⟨hd,hs⟩ := model_size hh
  obtain ⟨ha,hf⟩ := sample_size (z:=wave y) hp
  refine same_range _ _ (sample_injective hp hi)
    (sample_range hp _ (combine_wave (B:=B) c hc)) ?_
  rw [hf,bits_card,model_rank]
  exact hs

end Septic.Torus
