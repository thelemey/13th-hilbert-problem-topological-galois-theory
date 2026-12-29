import Septic.FormCount

/-! Записка 49, §7. Точная формула для канонической степени любой кривой. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

theorem CurveField.canonical_eq [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hd : d ≠ 0) : canonicalDegree d = 2 * (gapGenus F M:ℤ) - 2 := by
  refine le_antisymm (h.canonical_le hd) ?_
  obtain ⟨v,hv⟩ := h.has_place
  obtain ⟨n,hn,x,hp⟩ := (h.gap_bound hv).some_pole
  have hn' := h.derivative_ne hd (hp.transcendental hv hn)
  let D := (d x)⁻¹ • d
  have he : D x = 1 := by unfold D; rw [Derivation.smul_apply,smul_eq_mul,inv_mul_cancel₀ hn']
  have hD : D ≠ 0 := by intro h0; rw [h0,Derivation.zero_apply] at he; exact zero_ne_one he
  rw [h.degree_independent hd hD]
  have hw (w) (h' : CurvePlace F w) (hne : w ≠ v) : 0 ≤ canonicalCoeff D w := by
    have hu := h.uniformizer_bound h' h'.parameter D (hp.2.2 w h' hne)
    rw [he] at hu
    have hh := order_ge_of_bound one_ne_zero hu
    rw [order_of_unit _ (map_one _)] at hh
    unfold canonicalCoeff
    omega
  obtain ⟨A,hA⟩ := h.canonical_support hD
  let S := insert v A
  have hv' : v ∈ S := mem_insert_self _ _
  have hs : CanonicalSupport D S := hA.enlarge (by
    intro w hh
    rcases mem_insert.mp hh with rfl|hw'
    · exact hv
    exact hA.valid w hw') (subset_insert _ _)
  let T := (h.finite_gaps hv).toFinset
  let r := T.sup id + (-canonicalCoeff D v).toNat
  have ht (i) (hi : IsGap F v i) : i ≤ plusPole D v r v := by
    have hl : i ≤ T.sup id := le_sup (f := id) ((h.finite_gaps hv).mem_toFinset.mpr hi)
    rw [plusPole,if_pos rfl]
    unfold r
    omega
  have hh := h.count_forms hD hv hs hv' ht
  have he' : ((∑ w ∈ S, plusPole D v r w : ℕ) : ℤ) =
      canonicalDegree D + (r:ℤ) + 1 := by
    rw [Nat.cast_sum,hs.degree,add_assoc]
    have h₀ (w) (hw' : w ∈ S) : (plusPole D v r w:ℤ) =
        canonicalCoeff D w + if w = v then (r:ℤ)+1 else 0 := by
      unfold plusPole
      apply Int.toNat_of_nonneg
      split
      · subst w; unfold r; omega
      · rename_i hne; exact add_nonneg (hw w (hs.valid w hw') hne) le_rfl
    rw [sum_congr rfl h₀,sum_add_distrib]
    simp [hv']
  omega

end Septic
