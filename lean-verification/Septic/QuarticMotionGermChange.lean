import Septic.QuarticMotionConeGerm

/-! Записка 62. §6. Естественность формального изоморфизма при смене тестовой алгебры. -/
namespace Septic.QuarticMotion
open Finset MvPolynomial
open scoped Classical
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {J : Ideal A}
variable {q : Label → k} {p : Fin 3 → k} {u : k}
variable {x : Slot → A} {y : Label → A}
variable {B : Type} [CommRing B] [Algebra k B] {H : Ideal B}

theorem map_centered (f : A →+* B) (x : Slot → A) :
    centeredOutput (f ∘ x) = f ∘ centeredOutput x := by
  funext i
  simp [centeredOutput,expression]

theorem map_source (f : A →ₐ[k] B) (hf : ∀ a ∈ J, f a ∈ H)
    (hx : x ∈ sourceGerm J q p) : f ∘ x ∈ sourceGerm H q p := by
  obtain ⟨hx,hp,hs⟩ := hx
  refine ⟨fun i => ?_,?_,fun j => ?_⟩
  · have hh := hf _ (hx i)
    simp only [Pi.sub_apply,Function.comp_apply,map_sub,f.commutes] at hh
    exact hh
  · simpa only [map_prod,map_neg,map_one,Function.comp_apply] using congrArg f hp
  simpa only [map_sum,map_pow,map_zero,Function.comp_apply] using congrArg f (hs j)

variable [CharZero k]

theorem change_lift (hq : inputEquations (pack q p))
    (hn : ∀ i, q i ≠ 0) (hc : (univ.image q).card = 4)
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u)
    (hh : IsNilpotent H) (f : A →ₐ[k] B) (hf : ∀ a ∈ J, f a ∈ H)
    (hx : x ∈ sourceGerm J q p) {z : Slot → B} (hz : z ∈ sourceGerm H q p)
    (hy : centeredOutput z = f ∘ centeredOutput x) : z = f ∘ x := by
  have hm := map_source f hf hx
  obtain ⟨hr,hr'⟩ := maps_germ hq he hz
  exact (formal_inverse hq hn hc he hh hr hr').unique
    ⟨hz.1,hz.2,rfl⟩ ⟨hm.1,hm.2,(map_centered f.toRingHom x).trans hy.symm⟩

end Septic.QuarticMotion
