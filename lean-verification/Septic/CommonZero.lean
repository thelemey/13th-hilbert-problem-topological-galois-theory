import Septic.OriginHeight

/-! Записка 40, предложение 2. У m многочленов от n > m переменных
с общим нулём в начале координат есть ещё один общий нуль. -/
namespace Septic
open MvPolynomial

variable {k : Type} [Field k] [IsAlgClosed k] {m n : ℕ}

theorem common_zero (p : Fin m → MvPolynomial (Fin n) k)
    (h0 : ∀ i, aeval (0 : Fin n → k) (p i) = 0) (hm : m < n) :
    ∃ c : Fin n → k, c ≠ 0 ∧ ∀ i, aeval c (p i) = 0 := by
  let I := Ideal.span (Set.range p)
  let J := vanishingIdeal k ({0} : Set (Fin n → k))
  by_contra hn
  have he : zeroLocus k I = {0} := by
    unfold I
    rw [zeroLocus_span]
    ext x
    constructor
    · intro hx
      exact Set.mem_singleton_iff.mpr (Classical.byContradiction fun h =>
        hn ⟨x,h,fun i => hx _ ⟨i,rfl⟩⟩)
    · rintro (rfl : x = 0) _ ⟨i,rfl⟩
      exact h0 i
  have hr : J = I.radical := by
    unfold J
    rw [← he,vanishingIdeal_zeroLocus_eq_radical]
  have hJ : J ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance,hr.symm ▸ Ideal.le_radical⟩,?_⟩
    intro K hK _
    rw [hr]
    exact hK.1.radical_le_iff.mpr hK.2
  have hl : (n : ℕ∞) ≤ I.spanRank.toENat := (origin_height k n).trans
    (I.height_le_spanRank_toENat_of_mem_minimal_primes J hJ)
  have hc : I.spanRank ≤ Cardinal.mk (Fin m) :=
    (Submodule.spanRank_span_le_card (Set.range p)).trans Cardinal.mk_range_le
  have hh : (n : ℕ∞) ≤ (Cardinal.mk (Fin m)).toENat := hl.trans (Cardinal.toENat.monotone' hc)
  rw [Cardinal.mk_fin,map_natCast] at hh
  exact hm.not_ge (by exact_mod_cast hh)

end Septic
