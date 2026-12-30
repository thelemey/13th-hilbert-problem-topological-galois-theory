import Septic.PriceComplement
import Septic.PriceSectionJumps

/-! Записка 58. §8. При переходе к полю гиперплоскости теряется не более одного измерения. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical WithZero
variable {k M ι : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {x : ι → M} {p : MvPolynomial ι U} {m : MonomialOrder ι}
    {f : Valuation U ℤᵐ⁰ → ℤ} {r h : ℕ}
variable {V W : Submodule k U}

theorem rank_complement [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional (adjoin k (Set.range x)) M] (hw : W ≤ V) (hp : m.leadingCoeff p = 1)
    (hq : ∀ q, aeval x q = 0 → p ∣ q)
    (hb : ∀ q, (∀ t, coeff t (p*q) ∈ V) → ∀ t, coeff t q ∈ W) :
    finrank k V ≤ finrank (adjoin k (Set.range x)) (Submodule.span (adjoin k (Set.range x)) (U.val '' (V : Set U))) +
      finrank k W := by
  obtain ⟨T,ht⟩ := exists_isCompl W
  let Y := V ⊓ T
  have hd : Disjoint W Y := ht.disjoint.mono_right inf_le_right
  have hs : W ⊔ Y = V := by
    change W ⊔ (V ⊓ T) = V
    apply le_antisymm (sup_le hw inf_le_left)
    intro z hz
    have hm : z ∈ W ⊔ T := by rw [ht.sup_eq_top];trivial
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
    exact Submodule.mem_sup.mpr ⟨a,ha,b,⟨by
      simpa using V.sub_mem hz (hw ha),hb⟩,rfl⟩
  letI : FiniteDimensional k Y := Submodule.finiteDimensional_of_le
    (show Y ≤ V from inf_le_left)
  let b := Module.finBasis k Y
  have hi := b.linearIndependent.map' Y.subtype (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
  have hu := (independent_complement hp hq hb inf_le_left hd hi
    (fun i => (b i).property)).independent
  have he' : Submodule.span (adjoin k (Set.range x)) (Set.range (U.val ∘ Y.subtype ∘ b)) ≤
      Submodule.span (adjoin k (Set.range x)) (U.val '' (V : Set U)) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨_,(b i).property.1,rfl⟩)
  have hl := Submodule.finrank_mono he'
  rw [finrank_span_eq_card hu,Fintype.card_fin] at hl
  have he := W.finrank_sup_add_finrank_inf_eq Y
  rw [hs,hd.eq_bot,finrank_bot] at he
  omega

theorem degree_zero_series [CharZero M] [IsAlgClosed k]
    (hc : CurveField k U) (hd : Degree k f h) :
    FiniteDimensional k (divisorSpace k (timesDiv 0 f)) ∧
    finrank k (divisorSpace k (timesDiv 0 f)) = 1 := by
  obtain ⟨v,hv⟩ := hc.has_place
  let V := divisorSpace k (timesDiv 0 f)
  have he : Degree k (timesDiv 0 f) 0 := by simpa using hd.times 0
  obtain ⟨hf,hr⟩ := jump_dimension hc he (le_refl V) ⟨v,hv⟩
  have ht := card_filter_le (range (0+1)) (Occurs V (timesDiv 0 f) ⟨v,hv⟩)
  have hm : (1:U) ∈ V := by
    intro w
    simp [timesDiv]
  haveI : Nontrivial V := ⟨⟨⟨1,hm⟩,0,fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  have hp : 0 < finrank k V := finrank_pos
  rw [card_range] at ht
  change finrank k V = _ at hr
  unfold jumps at hr
  exact ⟨hf,show finrank k V = 1 by omega⟩

theorem section_rank [CharZero M] [IsAlgClosed k]
    [FiniteDimensional (adjoin k (Set.range x)) M]
    (hc : CurveField k U) (hd : Degree k f h)
    (hp : m.leadingCoeff p = 1)
    (hq : ∀ q, aeval x q = 0 → p ∣ q)
    (hs : ∀ w : Point k U, Size p w.val (WithZero.exp (f w.val))) :
    finrank k (divisorSpace k f) ≤ finrank (adjoin k (Set.range x))
      (Submodule.span (adjoin k (Set.range x)) (U.val '' (divisorSpace k f : Set U))) + 1 := by
  obtain ⟨v,hv⟩ := hc.has_place
  letI := (jump_dimension hc hd (le_refl _) ⟨v,hv⟩).1
  obtain ⟨hf,hr⟩ := degree_zero_series hc hd
  have he (w : Point k U) : 1 ≤ WithZero.exp (f w.val) := by
    have hh := (hs w).1 (m.degree p)
    rwa [show coeff (m.degree p) p = 1 from hp,map_one] at hh
  have hw : divisorSpace k (timesDiv 0 f) ≤ divisorSpace k f := by
    intro a ha w
    have hh := ha w
    simp only [timesDiv,Nat.cast_zero,zero_mul,WithZero.exp_zero] at hh
    exact hh.trans (he w)
  rw [← hr]
  refine rank_complement hw hp hq ?_
  intro q hq t
  have h₀ : p ≠ 0 := m.leadingCoeff_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have hu : ∀ t, coeff t (p*q) ∈ sections k (fun w : Point k U => w.val) point_bound
      (fun w => (1:ℤᵐ⁰) * WithZero.exp (f w.val)) := by
    simp only [one_mul];exact hq
  intro w
  simp only [timesDiv,Nat.cast_zero,zero_mul,WithZero.exp_zero]
  exact section_div point_bound hs (fun _ => 1) m h₀ q hu t w

end Septic.Price
