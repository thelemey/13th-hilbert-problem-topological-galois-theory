import Septic.CurveIndexNo356

/-! Записка 04. §6. Нижняя граница девяносто для линеаризованных расслоений с сечением. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    [IsAlgClosed k] [CharZero k] [CharZero D]

theorem lower_bound (h : CurveField k D) (hi : Function.Injective τ)
    (hp : 0 < m) (hb : Bundle τ m) : 90 ≤ m := by
  by_contra! hm
  let F := fixedField τ.range
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  letI : FiniteDimensional F D :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range D) D)
  letI : IsGalois F D := inferInstanceAs (IsGalois (FixedPoints.subfield τ.range D) D)
  let π : A7 ≃* Deck F :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv τ.range D)
  obtain ⟨rfl,hg,_,he,_,f,hd,hf,hfin,hn⟩ :=
    only_356 h hi π (fun _ _ => rfl) hp hm hb
  obtain ⟨w,hw⟩ := he 3 (by simp)
  obtain ⟨u,hu⟩ := he 5 (by simp)
  obtain ⟨v,hv⟩ := he 6 (by simp)
  obtain ⟨e,c,hc⟩ := has_array h hi hd hf hn
  have hfe : Preserved (τ.comp e.toMonoidHom) f := fun g x => hf (e g) x
  exact no_356 (τ:=τ.comp e.toMonoidHom) h (hi.comp e.injective) (e.trans π) (fun _ _ => rfl) hfe hd hc hg hw hu hv

theorem ninety {G : Type} [Group G] {σ : G →* (D ≃ₐ[k] D)}
    (e : G ≃* A7) (h : CurveField k D) (hi : Function.Injective σ)
    (hp : 0 < m) (hb : Bundle σ m) : 90 ≤ m := by
  obtain ⟨f,T,ht,hd,hf,hs⟩ := hb
  exact lower_bound (τ:=σ.comp e.symm.toMonoidHom) h (hi.comp e.symm.injective) hp
    ⟨f,T,ht,hd,fun g x => hf (e.symm g) x,hs⟩

end Septic.CurveIndex
