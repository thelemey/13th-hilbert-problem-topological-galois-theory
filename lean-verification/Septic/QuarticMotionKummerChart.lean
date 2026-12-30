import Septic.QuarticMotionFromKummer
import Septic.QuarticMotionMultiplicity

/-! Записка 62. §9. Совпадение мест по кратностям регулярных функций до степенной замены. -/
namespace Septic.QuarticMotion
open MvPowerSeries IntermediateField
open scoped Classical ENat
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {L : IntermediateField k M} {A : Subalgebra k M} {e : A →ₐ[k] k}

def OrderChart (e : A →ₐ[k] k) (ι : L →+* LocalFrac k) : Prop :=
  (∀ c : k, ι (algebraMap k L c) = intoLocal k (C c)) ∧
  ∀ (f : A) (hf : (f:M) ∈ L) (n : ℕ), MultiplicityAt e f n →
    ∃ u : MvPowerSeries (Fin 3) k, ι ⟨f,hf⟩ = intoLocal k u ∧ u.order = n

def KummerChart (L : IntermediateField k M) (e : A →ₐ[k] k) : Prop :=
  ∃ (ι : L →+* LocalFrac k) (m : ℕ) (hm : 0 < m), OrderChart e ι ∧
    ∀ x : M, (minpoly L x).Splits ((ramified k hm).comp ι)

theorem KummerChart.split (h : KummerChart L e) (ha : ∀ f : A, (f:M) ∈ L)
    (hv : ∀ a ∈ L, a ≠ 0 → ∃ (f g : A) (n m : ℕ),
      a = (f:M) / g ∧ MultiplicityAt e f n ∧ MultiplicityAt e g m ∧
        (a ∈ V ↔ m ≤ n)) : RationalSplitting k L V := by
  obtain ⟨ι,m,hm,⟨hc,he⟩,hs⟩ := h
  refine from_kummer hm hc ?_ hs
  intro a
  change (a : M) ∈ V ↔ ι a ∈ (plane_general k).localOrder
  by_cases hn : (a : M) = 0
  · rw [show a = 0 from Subtype.ext hn,map_zero]
    exact iff_of_true V.zero_mem (plane_general k).localOrder.zero_mem
  obtain ⟨f,g,p,q,hu,hf,hg,hv'⟩ := hv _ a.property hn
  obtain ⟨u,hfu,hp⟩ := he f (ha f) p hf
  obtain ⟨v,hgv,hq⟩ := he g (ha g) q hg
  have hz : v ≠ 0 := by
    intro hz
    rw [hz,order_zero] at hq
    exact ENat.coe_ne_top q hq.symm
  have hd : a = (⟨f,ha f⟩ : L) / ⟨g,ha g⟩ := Subtype.ext hu
  rw [hv',hd,map_div₀,hfu,hgv,(plane_general k).order_iff hz,hp,hq,Nat.cast_le]

end Septic.QuarticMotion
