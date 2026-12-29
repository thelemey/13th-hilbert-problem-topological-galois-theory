import Septic.MonodromyTransport
import Septic.RestrictGalois
import Septic.ThresholdFaithful

/-! Записка 53. В родах до 270 включительно общая форма для двух разных эквивариантных карт инвариантна. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {π : A7 ≃* (M ≃ₐ[E] M)} {z : E}

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois E M]

theorem Compatible.moved (hp : Compatible π u v) (hn : u ≠ v)
    (h : CurveField k M) (hm : a ∈ agreement u v) (g : A7) (hg : π g a ≠ a) :
    271 ≤ gapGenus k M := by
  have ha : a ∉ (⊥ : IntermediateField E M) := by
    rintro hh
    obtain ⟨b,rfl⟩ := mem_bot.mp hh
    exact hg ((π g).commutes b)
  have ht : Transcendental k a := by
    intro he
    have hh := mem_algebraicClosure_iff.mpr he
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
    obtain ⟨b,rfl⟩ := mem_bot.mp hh
    exact hg ((π g).commutes (⟨_,E.algebraMap_mem b⟩ : E))
  have hc := agreement_curve h ht hm
  have hi := (restricted_faithful π (agreement u v) hp.stable hm ha).1
  have hl := Threshold.faithful hc _ hi
  have hu := agreement_bound h hn hc
  omega

theorem Compatible.small [CharZero X] (hp : Compatible π u v) (hn : u ≠ v)
    (h : CurveField k M) (hg : gapGenus k M < 271) (hz : d z.val = 1)
    (he : pull d u z.val a = pull d v z.val a) : a ∈ E := by
  by_cases ha : a = 0
  · rw [ha];exact E.zero_mem
  have hd : d z.val ≠ 0 := hz ▸ one_ne_zero
  have ht : Transcendental k z.val := by
    intro h₀
    have hh := mem_algebraicClosure_iff.mpr h₀
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
    obtain ⟨b,hb⟩ := mem_bot.mp hh
    exact hd (hb ▸ d.map_algebraMap b)
  have hf (g r : A7) : π g (π r a/a) = π r a/a := by
    have hm := ratio_mem ht hd ha (hp.common r hz he) he
    exact by_contra (fun hh => hg.not_ge (hp.moved hn h hm g hh))
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hh : a ∈ Set.range (algebraMap E M) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g,rfl⟩ := π.surjective σ
    exact fixed_of_ratios π ha hf g
  obtain ⟨b,rfl⟩ := hh
  exact b.property

end Septic.Monodromy
