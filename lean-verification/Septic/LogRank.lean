import Septic.LogMotion

/-! Записка 48, лемма 2, формула (2). Ранг двойных отношений
равен размерности образа W в факторе по трём столбцам. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}

theorem rank_modulo {V : Type} [AddCommGroup V] [Module M V] [FiniteDimensional M V]
    (W P : Submodule M V) :
    finrank M (W.map P.mkQ) + finrank M (W ⊓ P : Submodule M V) = finrank M W := by
  have he := (P.mkQ.domRestrict W).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (P.mkQ.domRestrict W) = P.comap W.subtype := by
    rw [LinearMap.domRestrict,LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [LinearMap.range_domRestrict,hk,(Submodule.equivSubtypeMap W _).finrank_eq,
    Submodule.map_comap_subtype] at he
  simpa only [inf_comm] using he

theorem log_kernel (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (d : Derivation k M M) :
    (logPlane v).mkQ (logSpeed k v d) = 0 ↔ ∀ u ∈ crossField k v, d u = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_logPlane]
  constructor
  · rintro ⟨a,b,c,h⟩
    have hh : QuadraticVelocity d v := by
      refine ⟨a,b,c,fun i => ?_⟩
      have he := h i
      change d (v i)/v i = _ at he
      have hi' := hn i
      field_simp at he
      linear_combination he
    apply zero_on_generated
    rintro _ ⟨i,rfl⟩
    exact normalized_of_velocity d hh i
  · intro h
    obtain ⟨a,b,c,hh⟩ := velocity_of_normalized d hi (fun i => h _
      (subset_adjoin k _ (Set.mem_range_self i)))
    refine ⟨a,b,c,fun i => ?_⟩
    change d (v i)/v i = _
    rw [hh]
    have hi' := hn i
    field_simp

theorem log_range (k : Type) [Field k] [Algebra k M] (v : Label → M) :
    LinearMap.range ((logPlane v).mkQ.comp (logSpeed k v)) =
      (logSpan k v).map (logPlane v).mkQ := by
  rw [LinearMap.range_comp,logSpan,Submodule.map_sup]
  have he : Submodule.map (logPlane v).mkQ (Submodule.span M {1}) = ⊥ := by
    rw [eq_bot_iff,Submodule.map_le_iff_le_comap,← LinearMap.ker,Submodule.ker_mkQ,
      Submodule.span_le]
    exact Set.singleton_subset_iff.mpr (logPlane_one v)
  rw [he,sup_bot_eq]

theorem log_rank [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) :
    crossRank k v = ↑(finrank M (logSpan k v) -
      finrank M (logSpan k v ⊓ logPlane v : Submodule M (Label → M))) := by
  have hh : crossRank k v < Cardinal.aleph0 :=
    (crossRank_le k v).trans_lt (by rw [ht]; exact Cardinal.nat_lt_aleph0 3)
  have he := restriction_rank (crossField k v) (Cardinal.cast_toNat_of_lt_aleph0 hh).symm
    ((logPlane v).mkQ.comp (logSpeed k v)) (log_kernel hi hn)
  rw [log_range] at he
  have hr := rank_modulo (logSpan k v) (logPlane v)
  rw [← hr,Nat.add_sub_cancel,he,Cardinal.cast_toNat_of_lt_aleph0 hh]

end Septic
