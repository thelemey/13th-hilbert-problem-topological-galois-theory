import Septic.RatioParameters
import Septic.NormalizedRatios

/-! Записка 43, §6. Диагональное поле над E имеет степень 64.
В нём есть образующий, алгебраический над поверхностью. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField

variable {k E M T : Type} [Field k] [Field E] [Field M] [Field T]
    [Algebra k E] [Algebra k M] [Algebra E M] [Algebra E T]
    [Algebra M T] [IsScalarTower k E M] [IsScalarTower E M T]
    [CharZero k] [CharZero M] [IsGalois E M] [FiniteDimensional E M]
    {a : Label → M} {r : Label → T}

omit [CharZero k] [CharZero M] [IsGalois E M] [FiniteDimensional E M] in
theorem ratios_injective (ha : IndependentSquares a)
    (hi : Function.Injective a) (hr : RootRatios a r) : Function.Injective r := by
  intro i j h
  have he := hr.2 i
  rw [h,hr.2 j] at he
  exact hi ((div_left_inj' (ha.ne 0)).mp ((algebraMap M T).injective he.symm))

theorem ratio_diagonal (π : A7 ≃* (M ≃ₐ[E] M))
    (hπ : PermutesSeven π a) (hi : Function.Injective a)
    (hd : Algebra.trdeg k (adjoin k (Set.range a)) < 3)
    (he : Algebra.trdeg k E = 3) (ha : IndependentSquares a)
    (hr : RootRatios a r) (ht : adjoin M (Set.range r) = ⊤)
    (hn : finrank M T = 64) :
    ∃ R : IntermediateField E T, finrank E R = 64 ∧ MeetInBase E M R T ∧
      adjoin R (Set.range (algebraMap M T)) = ⊤ ∧ IsGalois R T ∧
      (∃ (B : IntermediateField k E) (z : R), Algebra.trdeg k B = 2 ∧
        IsAlgebraic B (z : T) ∧ E⟮z⟯ = ⊤) ∧
      ∃ (τ : A7 ≃* (T ≃ₐ[R] T)), (∀ g z, τ g (algebraMap M T z) = algebraMap M T (π g z)) ∧
        PermutesSeven τ (normalizedRoot r) ∧ Function.Injective (normalizedRoot r) := by
  letI : FiniteDimensional M T := finite_of_finrank_pos (by rw [hn]; decide)
  letI := FiniteDimensional.trans E M T
  obtain ⟨B,hb,hc,hg,ha'⟩ := ratio_parameters π hπ hi hd he
  letI : IsScalarTower B M T := IsScalarTower.of_algebraMap_eq fun b => by
    rw [IsScalarTower.algebraMap_apply B E T,IsScalarTower.algebraMap_apply B E M,
      IsScalarTower.algebraMap_apply E M T]
  obtain ⟨γ,hγ,hy⟩ := ratio_action π hπ ha hr hn
  obtain ⟨τ,hτ⟩ := diagonal_action π γ hγ
  let R := fixedField γ.range
  obtain ⟨z,hz,hz'⟩ := intermediate_primitive hc (ratio_generated hg ha' hr ht) R
  refine ⟨R,(diagonal_degree π γ hγ).trans hn,diagonal_meet π γ hγ,
    diagonal_generate π γ hγ,galois_fixed _,⟨B,z,hb,hz.algHom (R.val.restrictScalars B),hz'⟩,
    τ,?_,?_,?_⟩
  · intro g z
    rw [hτ,hγ]
  · intro g i
    rw [hτ,normalized_permutation γ hy (hr.ne ha)]
  · intro i j hij
    exact ratios_injective ha hi hr ((div_left_inj' (hr.sum_ne ha)).mp hij)

end Septic
