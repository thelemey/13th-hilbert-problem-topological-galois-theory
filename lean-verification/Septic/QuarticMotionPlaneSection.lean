import Septic.QuarticMotionProjectedJet
import Septic.QuarticMotionInputResidues
import Septic.QuarticMotionIndexOne

/-! Записка 62. §8. Совместное описание ограничения и продолжения нормирования. -/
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
variable {l : Label} [Algebra k (Resid V)]

structure PlaneSection (V : ValuationSubring M) [Algebra k (Resid V)]
    (A B Z' : M) (X : Label → M) (U W Z : M) (t : Label → k) (p : Fin 3 → k)
    (σ : outputField k X U W Z →ₐ[k] Resid V) (i j l : Label) : Prop where
  on_output : ∀ a : outputField k X U W Z, Reduces V (a : M) (σ a)
  nonzero : projected (algebraMap k (Resid V)) t p σ.toRingHom i ≠ 0
  ratios : ∀ m, Reduces V (increment X t m / increment X t i)
    (projected (algebraMap k (Resid V)) t p σ.toRingHom m /
      projected (algebraMap k (Resid V)) t p σ.toRingHom i)
  general : AlgebraicIndependent k
    (twoRatios (projected (algebraMap k (Resid V)) t p σ.toRingHom) i j l)
  input : Parameter V ((septicField k A B Z' X).restrictScalars k) (increment X t i)
  extension : Parameter V ((septicField k A B Z' X).restrictScalars k ⊔ adjoin k (Set.range ![U,W,Z]))
    (increment X t i)
  lower : {s | ∃ x ∈ (septicField k A B Z' X).restrictScalars k, Reduces V x s} =
    (adjoin k (Set.range (twoRatios (projected (algebraMap k (Resid V)) t p σ.toRingHom) i j l)) :
      Set (Resid V))
  upper : {s | ∃ x ∈ (septicField k A B Z' X).restrictScalars k ⊔ adjoin k (Set.range ![U,W,Z]),
    Reduces V x s} = Set.range σ

variable [CharZero M] [CharZero (Resid V)]
    {σ' : outputField k X U W Z →ₐ[k] Resid V}

set_option maxHeartbeats 800000 in
theorem plane_section (h : Limits (algebraMap k (Resid V)) X U W Z t p)
    (hx : RootLabels A B Z' X) (hm : ∀ a : outputField k X U W Z, Reduces V (a : M) (σ' a))
    (hu : Uniform σ'.toRingHom (outputDifference X ![U,W,Z] 1)
      (adjoin (outputField k X U W Z) (coordinateSet X ![U,W,Z])))
    (he : u ≠ 0) (hy : Reduces V (c * (values X (quartic U W Z) 1 - values X (quartic U W Z) 0)) u)
    (hj : ∀ m, Jet (algebraMap k (Resid V)) c (X m) (t m) (d m))
    (hb : BlockSums (algebraMap k (Resid V) ∘ t) d) (hd : Big k d)
    (hp : d = u • projected (algebraMap k (Resid V)) t p σ'.toRingHom) :
    ∃ i j l, PlaneSection V A B Z' X U W Z t p σ' i j l := by
  obtain ⟨i,j,l,hi,hh⟩ := hd.independent
  change AlgebraicIndependent k (twoRatios d i j l) at hh
  obtain ⟨_,_,hl⟩ := input_residues h.base hx hj h.four hb hi hh
  obtain ⟨h₁,h₂⟩ := index_one hu hx (hj i) hi he hy
  rw [projective_ratios he hp] at hh hl
  refine ⟨i,j,l,hm,?_,?_,hh,h₁,h₂,hl,?_⟩
  · rw [hp,Pi.smul_apply,smul_eq_mul] at hi
    exact (mul_ne_zero_iff.mp hi).2
  · intro m
    have hc := (mul_ne_zero_iff.mp ((hj i).slope.ne_zero hi)).1
    have hr := (hj m).slope.div (hj i).slope hi
    rw [mul_div_mul_left _ _ hc,hp,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_div_mul_left _ _ he] at hr
    exact hr
  rw [← output_field k U W Z hx]
  exact hu.residues

end Septic.QuarticMotion
