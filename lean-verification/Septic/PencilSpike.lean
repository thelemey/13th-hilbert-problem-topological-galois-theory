import Septic.PencilParameters
import Septic.SpikeLimit

/-! Записка 44, §4. На общей карте пучков замена двух параметров
даёт семейство из доказательства записки. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {x t : Label → M} {A B C : M}

theorem Pencil.spike (h : Pencil t x A B C) (ht : ∀ i, t i ∈ D)
    (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k x) (hi : Function.Injective x) :
    A ≠ 0 ∧ ∃ p e : M, Transcendental D p ∧ Transcendental D⟮p⟯ e ∧
      ∀ i, (A*t i+B)*Septic.spike t p e i =
        A*t i^2-C+B/A*(A*t i+B) := by
  obtain ⟨ha,hb,_⟩ := h.generic ht hd hx hi
  let b := B/A
  let c := C/A
  let e := b+t 0
  let p := t 0+(b^2-c)/e
  have hn (i) : t i+b ≠ 0 := by
    intro hz
    have hu : b ∈ D := (eq_neg_of_add_eq_zero_right hz).symm ▸ D.neg_mem (ht i)
    exact hb (isAlgebraic_algebraMap (⟨b,hu⟩ : D))
  have he : e ≠ 0 := by unfold e; rw [add_comm]; exact hn 0
  have hp : (p-t 0)*e = b^2-c := by rw [show p = _ from rfl,add_sub_cancel_left,div_mul_cancel₀ _ he]
  let T := D⟮p⟯⟮e⟯
  have hm : t 0 ∈ T := parameter_mem D p e (ht _)
  have he' : e ∈ T := mem_adjoin_simple_self D⟮p⟯ e
  have hb' : b ∈ T := by
    rw [show b = e-t 0 by unfold e; ring]
    exact T.sub_mem he' hm
  have hc : c ∈ T := by
    rw [show c = b*b-(p-t 0)*e by rw [hp]; ring]
    exact T.sub_mem (T.mul_mem hb' hb') (T.mul_mem (T.sub_mem (first_parameter_mem D p e) hm) he')
  obtain ⟨h₁,h₂⟩ := h.parameters ht hd hx ha (by rw [div_self ha]; exact T.one_mem) hb' hc
  refine ⟨ha,p,e,h₁,h₂,fun i => ?_⟩
  have hw : (t i+b)*Septic.spike t p e i = t i^2-c+b*(t i+b) := by
    rw [Septic.spike,show t i-t 0+e = t i+b by unfold e; ring,
      mul_add,mul_div_cancel₀ _ (hn i)]
    linear_combination hp
  have hB : A*b = B := mul_div_cancel₀ _ ha
  have hC : A*c = C := mul_div_cancel₀ _ ha
  change _ = _ + b*(A*t i+B)
  linear_combination A*hw + (b-Septic.spike t p e i)*hB - hC

theorem spike_pair {a b c d e f : M} (hn : ∀ i, d*t i^2+e*t i+f ≠ 0)
    (he : ∀ i, (d*t i^2+e*t i+f)*x i = a*t i^2+b*t i+c)
    (ha : a*e-b*d ≠ 0) {g : Label → M} {r : M}
    (hg : ∀ i, ((a*e-b*d)*t i+(a*f-c*d))*g i =
      (a*e-b*d)*t i^2-(b*f-c*e)+r*((a*e-b*d)*t i+(a*f-c*d))) :
    ProjectivePair g x := by
  apply ProjectivePair.symm
  refine ⟨e-r*d,-b+r*a,-d,a,?_,fun i => ?_⟩
  · convert ha using 1
    ring
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left (hn i)
  linear_combination (-d*g i-e+r*d)*he i + hg i

end Septic
