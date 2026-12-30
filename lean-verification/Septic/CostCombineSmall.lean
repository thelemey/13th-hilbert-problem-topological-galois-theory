import Septic.CostGaloisLimit
import Septic.TorusInertiaSigns

/-! Записка 60. §2. Конечный набор условий о нулевых вычетах кодируется одним элементом с целыми сопряжёнными. -/
namespace Septic.Cost
open Finset Torus IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K : IntermediateField k Ω}
    [IsGalois K Ω] {V : ValuationSubring Ω}
open HasseWitt
variable [Algebra k (Resid V)] [Infinite k]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))

include hc

theorem combine_two (K : IntermediateField k Ω) [IsGalois K Ω]
    (x y : Ω) (hx : Reduces V x 0) (hy : Reduces V y 0) :
    ∃ z, Reduces V z 0 ∧ ∀ g : Ω ≃ₐ[K] Ω,
      Reduces V (g z) 0 → Reduces V (g x) 0 ∧ Reduces V (g y) 0 := by
  let T := {p : Ω × Ω | p ∈ (Set.range fun g : Ω ≃ₐ[K] Ω => g x) ×ˢ
    (Set.range fun g : Ω ≃ₐ[K] Ω => g y) ∧ ¬ (Reduces V p.1 0 ∧ Reduces V p.2 0)}
  haveI : Finite T := ((finite_conjugates K x).prod (finite_conjugates K y)).subset
    (fun p h => h.1 : T ⊆ _)
  have hl : BaseLifts k k V := fun c => ⟨c,hc c⟩
  obtain ⟨c,_,hr,ha⟩ := hl.avoid (fun p : T => p.val.1) (fun p => p.val.2)
    (fun p => p.property.2)
  refine ⟨x + algebraMap k Ω c * y,by simpa using hx.add (hr.mul hy),fun g hg => ?_⟩
  by_contra hn
  rw [map_add,map_mul,show g (algebraMap k Ω c) = algebraMap k Ω c from (overBase K g).commutes c] at hg
  exact ha ⟨(g x,g y),⟨⟨g,rfl⟩,⟨g,rfl⟩⟩,hn⟩ hg

theorem combine_small (K : IntermediateField k Ω) [IsGalois K Ω]
    (S : Finset Ω) :
    ∃ z, Reduces V z 0 ∧ ∀ g : Ω ≃ₐ[K] Ω, Reduces V (g z) 0 →
      ∀ a ∈ S, Reduces V a 0 → Reduces V (g a) 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Reduces.zero V,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨y,hy,hs⟩ := ih
    by_cases hx : Reduces V x 0
    · obtain ⟨z,hz,hh⟩ := combine_two hc K x y hx hy
      refine ⟨z,hz,fun g hg a ha he => ?_⟩
      rcases mem_insert.mp ha with rfl|ha
      · exact (hh g hg).1
      exact hs g (hh g hg).2 a ha he
    refine ⟨y,hy,fun g hg a ha he => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact (hx he).elim
    exact hs g hg a ha he

theorem bounded_conjugates (K : IntermediateField k Ω) [IsGalois K Ω]
    (x : Ω) (hx : Reduces V x 0) :
    ∃ z, Reduces V z 0 ∧ ∀ g : Ω ≃ₐ[K] Ω,
      ∃ r, Reduces V (g z) r ∧ (r = 0 ↔ Reduces V (g x) 0) := by
  let S := Set.range fun g : Ω ≃ₐ[K] Ω => g x
  haveI : Finite S := finite_conjugates K x
  have hl : BaseLifts k k V := fun c => ⟨c,hc c⟩
  obtain ⟨c,_,hr,hd⟩ := hl.avoid (fun p : S => p.val) (fun _ => 1)
    (fun _ h => zero_ne_one (h.2.unique (Reduces.one V)))
  simp only [mul_one] at hd
  refine ⟨x / (x + algebraMap k Ω c),?_,fun g => ?_⟩
  · obtain ⟨_,hu,hv⟩ := normalize_fraction hr (hd ⟨x,1,rfl⟩)
    rwa [hv.mpr hx] at hu
  rw [map_div₀,map_add,show g (algebraMap k Ω c) = algebraMap k Ω c from (overBase K g).commutes c]
  exact normalize_fraction hr (hd ⟨g x,g,rfl⟩)

end Septic.Cost
