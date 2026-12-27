import Septic.LogRank

/-! Записка 48. При ранге три логарифмические производные
вместе с единицей дают ровно четыре независимых столбца. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}

theorem three_directions [CharZero M] (ht : Algebra.trdeg k M = 3) :
    FiniteDimensional M (Derivation k M M) ∧ finrank M (Derivation k M M) = 3 := by
  obtain ⟨b,hb⟩ := finite_coordinates (n := 3) ht
  have hi : Function.Injective (sampleDerivations k b) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun d hd =>
      derivation_zero_of_basis hb d (fun i => congrFun hd i)))
  let e := LinearEquiv.ofBijective (sampleDerivations k b) ⟨hi,sample_surjective hb.1⟩
  exact ⟨e.symm.finiteDimensional,by rw [e.finrank_eq,finrank_pi,Fintype.card_fin]⟩

theorem logSpan_le_four [CharZero M] (ht : Algebra.trdeg k M = 3) (v : Label → M) :
    finrank M (logSpan k v) ≤ 4 := by
  obtain ⟨_,hr⟩ := three_directions ht
  have he := (logSpeed k v).finrank_range_le
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (logSpeed k v))
    (Submodule.span M {1})
  rw [finrank_span_singleton (one_ne_zero : (1 : Label → M) ≠ 0)] at hh
  unfold logSpan
  omega

theorem logSpan_four [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) (hr : crossRank k v = 3) :
    finrank M (logSpan k v) = 4 := by
  have hh := logSpan_le_four ht v
  have he := log_rank ht hi hn
  rw [hr] at he
  have h3 := congrArg Cardinal.toNat he
  simp at h3
  have hl : Submodule.span M {(1 : Label → M)} ≤ logSpan k v ⊓ logPlane v :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨logSpan_one _ _,logPlane_one _⟩)
  have hc := Submodule.finrank_mono hl
  rw [finrank_span_singleton (one_ne_zero : (1 : Label → M) ≠ 0)] at hc
  omega

end Septic
