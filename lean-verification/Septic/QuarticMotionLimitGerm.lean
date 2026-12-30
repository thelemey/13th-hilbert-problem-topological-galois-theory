import Septic.QuarticMotionGermChange
import Septic.QuarticMotionUniformLimit

/-! Записка 62. §6. Изоморфизм формальных ростков при каждом пределе из §3. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}

variable [CharZero k] [CharZero M]

omit [CharZero k] in
theorem Limits.input_equations (h : Limits r X U W Z t p) (hx : RootLabels A B Z' X) :
    inputEquations (pack t p) := by
  let R := CoordinateRing k X ![U,W,Z]
  let Y := rootEntry k X ![U,W,Z]
  have hr : ∀ a ∈ coordinateSet X ![U,W,Z], ∃ b, Reduces V a (r b) := by
    rintro a (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,h.inputs i⟩
    exact ⟨_,h.coeffs i⟩
  obtain ⟨e,he⟩ := point_specialization h.base hr
  have ht (i : Label) : e (Y i) = t i := r.injective ((he (Y i)).unique (h.inputs i))
  have hp := congrArg e (entry_product k ![U,W,Z] (input_product hx))
  change e (∏ i, Y i) = e (-1) at hp
  simp only [map_prod,map_neg,map_one,ht] at hp
  refine ⟨hp,?_⟩
  intro j
  have hs := congrArg e (entry_moment k ![U,W,Z] (hamilton_powers (septic_hamilton hx))
    (j.val+1) (by omega) (by omega))
  change e (∑ i, Y i ^ (j.val+1)) = e 0 at hs
  simp only [map_sum,map_pow,ht,map_zero] at hs
  exact hs

theorem Limits.germ (h : Limits r X U W Z t p) (hx : RootLabels A B Z' X)
    {T : Type} [CommRing T] [Algebra k T] {J : Ideal T} (hj : IsNilpotent J)
    (C : Set (Label → T)) :
    Set.BijOn centeredOutput (sourceGerm J t p ∩ centeredOutput ⁻¹' C) (targetGerm J ∩ C) := by
  have hn (i : Label) : t i ≠ 0 := (map_ne_zero_iff r r.injective).mp (h.nonzero i)
  have hc : (univ.image t).card = 4 := by
    have hh := h.four
    rwa [← image_image,card_image_of_injective _ r.injective] at hh
  obtain ⟨z,he⟩ := h.lift_equation (RingHom.id k) r (fun _ => rfl)
  exact cone_germ (h.input_equations hx) hn hc (u:=z) he hj C

end Septic.QuarticMotion
