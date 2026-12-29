import Septic.FrobeniusMatrixCriterion

/-! Записка 54. §6. Теорема 4 с условием (4) на неподвижные тензоры. -/
namespace Septic.Frobenius
open Polynomial Ninety IntermediateField
open scoped Classical IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    {x : Label → M} {i : Label} {w : M} {l s : E}
    (π : A7 ≃* (M ≃ₐ[E] M)) (hx : PermutesSeven π x) (hi : Function.Injective x)
    (hw : w ∈ E⟮x i⟯) (hn : w ∉ Set.range (algebraMap E M))
    (hf : Ninety.f (algebraMap E M l) w = algebraMap E M s)
variable {V : ValuationSubring M} {k : Type} [Field k] [CharP k 17] [IsAlgClosed k]
    [Algebra k (Resid V)] [CharP (Resid V) 17] {τ : A7 →* (Resid V ≃ₐ[k] Resid V)}
    (hr : ∀ g x u, Reduces V x u → Reduces V (π g x) (τ g u))
    (hl : Reduces V (algebraMap E M l) 14)

include hx hi hw hn hf hr hl

omit [CharP k 17] in
theorem nonzero_invariant (h : CurveField k (Resid V)) :
    ∃ t ∈ invariantSpace h τ, t ≠ 0 ∧
      ∀ a b, a ≠ b → forgetKernel (entries t) a b ≠ 0 := by
  obtain ⟨W,hs,hu⟩ := obstruction π hx hi hw hn hf hr hl h
  obtain ⟨t,ht,he⟩ := System.realize h hs
  refine ⟨t,ht,?_,by rwa [he]⟩
  intro hz
  have hh : W = 0 := he.symm.trans ((entries_zero_iff t).mpr hz)
  exact hu 0 1 (by decide) (by rw [hh];rfl)

omit [CharP k 17] hn in
theorem one_field_invariants (h : CurveField k (Resid V)) (hz : invariantSpace h τ = ⊥) :
    w ∈ Set.range (algebraMap E M) :=
  one_field π hx hi hw hf hr hl h ((invariant_vanishes h τ).mp hz)

omit hx hi hw hn hf [CharP k 17] [IsGalois E M] in
theorem good_of_invariants (h : CurveField k (Resid V)) (hz : invariantSpace h τ = ⊥) :
    GoodPlace π l :=
  ⟨V,k,inferInstance,inferInstance,inferInstance,inferInstance,τ,h,hr,hl,(invariant_vanishes h τ).mp hz⟩

end Septic.Frobenius
