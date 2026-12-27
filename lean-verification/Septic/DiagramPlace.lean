import Septic.SpecialLabels

/-! Записка 47. Существование места с нужной редукцией всех
десяти независимых параметров и семи алгебраических корней. -/
namespace Septic.Diagram
open IsLocalRing Polynomial
variable {M : Type} [Field M] {V : ValuationSubring M}
    {a b c : M} {x : Label → M}

namespace Sample

theorem scalar_roots : ∀ i, f 1 1 169 (roots i).fst = 0 := by
  unfold f
  decide +kernel

structure AtSample (V : ValuationSubring M) (j : F →+* Resid V)
    (a b c : M) (x T : Label → M) : Prop where
  first : Reduces V a (j 1)
  second : Reduces V b (j 1)
  third : Reduces V c (j 169)
  labels : ∀ i, Reduces V (x i) (j (roots i).fst)
  right : ∀ i, Reduces V (T i) (j (targets i))

theorem sample_place [IsAlgClosed M] {T : Label → M}
    (hi : AlgebraicIndependent ℤ (Sum.elim T ![a,b,c])) (hx : RootLabels a b c x) :
    ∃ (V : ValuationSubring M) (j : F →+* Resid V) (e : Equiv.Perm Label),
      AtSample V j a b c (x ∘ e) T := by
  obtain ⟨V,j,h⟩ := prime_specialization hi (Sum.elim targets ![1,1,169])
  have hr : Function.Injective (fun i => (roots i).fst) := by
    intro i l he
    exact Classical.byContradiction fun hn => distinct_roots i l hn he
  obtain ⟨e,he⟩ := lift_labels j hr scalar_roots hx (h (.inr 0)) (h (.inr 1)) (h (.inr 2))
  exact ⟨V,j,e,h (.inr 0),h (.inr 1),h (.inr 2),he,fun i => h (.inl i)⟩

theorem sample_independent {k E : Type} [Field k] [CharZero k] [Field E]
    [Algebra k M] [Algebra k E] [Algebra E M] [IsScalarTower k E M]
    {T : Label → M} (h : AlgebraicIndependent k ![a,b,c])
    (hu : Set.range ![a,b,c] ⊆ Set.range (algebraMap E M))
    (ht : AlgebraicIndependent E T) :
    AlgebraicIndependent ℤ (Sum.elim T ![a,b,c]) :=
  (h.sumElim_of_tower hu ht).restrictScalars (FaithfulSMul.algebraMap_injective ℤ k)

end Sample
end Septic.Diagram
