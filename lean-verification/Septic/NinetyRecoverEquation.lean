import Septic.NinetyGeneralPair
import Septic.NinetyRegularInside

/-! Записка 52. §8. Два вложения общего сечения с одинаковыми метками имеют один коэффициент при свободном параметре. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField

variable {F Ω B T : Type} [Field F] [Field Ω] [Field B] [Field T]
    [Algebra F Ω] [Algebra B T] {C : IntermediateField F Ω}
    {b t u v : Ω} {r : T} {S : Set T}

theorem recover_equation (h : AlgebraicIndependent C ![b,t])
    (hu : u ∈ C) (hv : v ∈ C)
    (p s : T →+* Ω) (hp : ∀ a, p (algebraMap B T a) ∈ C)
    (hs : ∀ a, s (algebraMap B T a) ∈ C)
    (ep : p r + t * u = b) (es : s r + t * v = b)
    (gen : adjoin B S = ⊤) [Algebra.IsAlgebraic B⟮r⟯ T]
    (he : ∀ a ∈ S, s a = p a) :
    u = v := by
  let D := C⟮p r⟯
  have hm (x : Ω) (hx : x ∈ C) : x ∈ D := D.algebraMap_mem (⟨x,hx⟩ : C)
  have ht : Transcendental D t := by
    have hh := (change_pair h (⟨u,hu⟩ : C)).2
    change Transcendental C⟮b - t * u⟯ t at hh
    rwa [← ep,add_sub_cancel_right] at hh
  let A := algebraicClosure D Ω
  have hx (x : T) : p x ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    refine transport_adjoin p (fun a => algebraic_mem_of (hm _ (hp a))) ?_
      (Algebra.IsAlgebraic.isAlgebraic (R:=B⟮r⟯) x)
    rintro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact algebraic_mem_of (mem_adjoin_simple_self C (p r))
  have hy : s r ∈ A := generated_mem s A gen
    (fun a => mem_algebraicClosure_iff.mpr (algebraic_mem_of (hm _ (hs a))))
    (fun a ha => (he a ha).symm ▸ hx a) r
  by_contra hn
  have heq : t = (s r - p r) / (u - v) := by
    apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
    linear_combination ep - es
  apply ht
  rw [heq]
  exact mem_algebraicClosure_iff.mp (A.div_mem (A.sub_mem hy (hx r))
    (mem_algebraicClosure_iff.mpr (algebraic_mem_of (hm _ (C.sub_mem hu hv)))))

end Septic.Ninety
