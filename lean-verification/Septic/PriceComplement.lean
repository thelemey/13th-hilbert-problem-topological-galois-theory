import Septic.PriceRelations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 58. §2. Старший коэффициент задаёт дополнение, независимое над полем координат. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}
variable {V W : Submodule k U} {p : MvPolynomial ι U} {u : J → U}

variable {m : MonomialOrder ι}

theorem independent_complement (hp : m.leadingCoeff p = 1)
    (hq : ∀ q, aeval x q = 0 → p ∣ q)
    (hb : ∀ q, (∀ t, coeff t (p*q) ∈ V) → ∀ t, coeff t q ∈ W)
    {Y : Submodule k U} (hy : Y ≤ V) (hd : Disjoint W Y)
    (hu : LinearIndependent k u) (hv : ∀ i, u i ∈ Y) :
    FreeAt k x (U.val ∘ u) := by
  intro c hc
  apply series_zero hu
  obtain ⟨q,he⟩ := hq (series c u) (by rw [series_eval];exact hc)
  have hh (t) : coeff t (p*q) ∈ Y := by rw [← he];exact series_mem c u hv t
  by_cases hn : q = 0
  · rw [he,hn,mul_zero]
  have h₀ : p ≠ 0 := m.leadingCoeff_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have hw : m.leadingCoeff q ∈ W := hb q (fun t => hy (hh t)) (m.degree q)
  have hz : m.leadingCoeff (p*q) ∈ Y := hh (m.degree (p*q))
  rw [m.leadingCoeff_mul h₀ hn,hp,one_mul] at hz
  exact False.elim (m.leadingCoeff_ne_zero_iff.mpr hn (Submodule.disjoint_def.mp hd _ hw hz))

theorem increment_upper [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional (adjoin k (Set.range x)) M] (hw : W ≤ V) (hp : m.leadingCoeff p = 1)
    (hq : ∀ q, aeval x q = 0 → p ∣ q)
    (hb : ∀ q, (∀ t, coeff t (p*q) ∈ V) → ∀ t, coeff t q ∈ W) :
    finrank k V ≤ finrank (adjoin k (Set.range x)) (Submodule.span (adjoin k (Set.range x)) (U : Set M)) +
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
      Submodule.span (adjoin k (Set.range x)) (U : Set M) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact (Y.subtype (b i)).property)
  have hl := Submodule.finrank_mono he'
  rw [finrank_span_eq_card hu,Fintype.card_fin] at hl
  have he := W.finrank_sup_add_finrank_inf_eq Y
  rw [hs,hd.eq_bot,finrank_bot] at he
  omega

end Septic.Price
