import Septic.FormGap

/-! Записка 49, §7. След функции с ненулевым вычетом ровно в одной точке слоя. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

theorem trace_unit_sum {N Γ ι : Type} [Field N] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] (V : Valuation N Γ) (y : ι → N) (c : N)
    (hu : V c = 1) (hn : ∀ t : ℕ, 0 < t → V (t:N) = 1)
    (hi : ∃ i, V (y i) = 1)
    (hy : ∀ i, V (y i) < 1 ∨ V (y i - c) < 1) :
    V (∑ i, y i) = 1 := by
  let T := univ.filter (fun i => V (y i) = 1)
  have ht : 0 < T.card := by
    obtain ⟨i,hi⟩ := hi
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let f (i : ι) := if V (y i) = 1 then c else 0
  have he : V (∑ i, f i) = 1 := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,map_mul,hn _ ht,hu,one_mul]
  have hs : V ((∑ i, y i) - ∑ i, f i) < 1 := by
    rw [← sum_sub_distrib]
    apply V.map_sum_lt one_ne_zero
    intro i _
    unfold f
    rcases hy i with hh|hh
    · rwa [if_neg hh.ne,sub_zero]
    rw [if_pos ((V.map_eq_of_sub_lt (hh.trans_eq hu.symm)).trans hu)]
    exact hh
  exact (V.map_eq_of_sub_lt (hs.trans_eq he.symm)).trans he

theorem CurveField.trace_focus [CharZero M] [IsAlgClosed F]
    {K : IntermediateField F M} [FiniteDimensional K M]
    (h : CurveField F M) (hv : CurvePlace F v) (hx : Transcendental F x)
    (hm : x ∈ K) (hl : v x < 1) (ha : v a = 1)
    (hs : ∀ w, CurvePlace F w → w x < 1 → w ≠ v → w a < 1) :
    v (localTrace K a) = 1 := by
  obtain ⟨c,hc⟩ := h.residue hv ha.le
  let u := algebraMap F M c
  have hu : v u = 1 := by
    have hh := v.map_neg (a-u)
    rw [neg_sub] at hh
    exact (v.map_eq_of_sub_lt ((hh.trans_lt hc).trans_eq ha.symm)).trans ha
  obtain ⟨V,hV⟩ := extend_curve_place v (algebraMap M (AlgebraicClosure M))
  let j := algebraMap M (AlgebraicClosure M)
  have ht : V.valuation (j (localTrace K a)) = 1 := by
    unfold j
    rw [local_trace_sum]
    apply trace_unit_sum _ _ (j u) (hV.unit hu)
    · intro t hpos
      have hh : v (t:M) = 1 := val_one_of_order (Nat.cast_ne_zero.mpr hpos.ne')
        (by simpa only [map_natCast] using hv.constant_order (t:F))
      simpa only [Valuation.comap_apply,map_natCast] using hV.unit hh
    · exact ⟨IsScalarTower.toAlgHom K M (AlgebraicClosure M),hV.unit ha⟩
    intro σ
    obtain ⟨w,hw,ho,hs'⟩ := h.conjugate_place hv hV hx hm hl σ (fun _ => rfl)
    by_cases hw' : w = v
    · subst w
      right
      have he : σ u = j u := σ.commutes (⟨u,K.algebraMap_mem c⟩ : K)
      rw [← he,← map_sub]
      exact ho.small _ hc
    exact Or.inl (ho.small a (hs w hw hs' hw'))
  exact (hV.reflect ht.le).eq_or_lt.resolve_right fun he => (hV.small _ he).ne ht

end Septic
