import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Adjoin.Polynomial

/-! Записка 04. §4. Инъективность на одном шаге присоединения корня по числу его сопряжённых. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k R K ι : Type} [Field k] [CommRing R] [Algebra k R] [CommRing K] [IsDomain K]
    {φ : R →+* K} {A : Subalgebra k R} {x : R} {y : ι → K}

def Separates (φ : R →+* K) (A : Subalgebra k R) :=
  ∀ a ∈ A, φ a = 0 → a = 0

def FixesImage (φ : R →+* K) (A : Subalgebra k R) (g : K →+* K) :=
  ∀ a ∈ A, g (φ a) = φ a

omit [IsDomain K] in
theorem FixesImage.polynomial {g : K →+* K} (hg : FixesImage φ A g) (p : A[X]) (x : R) :
    g (φ (aeval x p)) = (p.map (φ.comp (algebraMap A R))).eval (g (φ x)) := by
  have he : g.comp (φ.comp (algebraMap A R)) = φ.comp (algebraMap A R) :=
    RingHom.ext fun a => hg a.val a.property
  rw [aeval_def,hom_eval₂,hom_eval₂,he,eval_map]

omit [IsDomain K] in
theorem FixesImage.adjoin {g : K →+* K} (hg : FixesImage φ A g) (hx : g (φ x) = φ x) :
    FixesImage φ ((Algebra.adjoin A {x}).restrictScalars k) g := by
  intro a ha
  obtain ⟨p,rfl⟩ := Algebra.adjoin_mem_exists_aeval A x (show a ∈ Algebra.adjoin A {x} from ha)
  rw [hg.polynomial,hx,eval_map,aeval_def,hom_eval₂]

theorem Separates.adjoin [Fintype ι] (h : Separates φ A)
    {p : A[X]} (hm : p.Monic) (hr : aeval x p = 0) (hd : p.natDegree = Fintype.card ι)
    (hi : Function.Injective y)
    (ho : ∀ i, ∃ g : K →+* K, FixesImage φ A g ∧ g (φ x) = y i) :
    Separates φ ((Algebra.adjoin A {x}).restrictScalars k) := by
  intro a ha he
  obtain ⟨q,hq⟩ := Algebra.adjoin_mem_exists_aeval A x (show a ∈ Algebra.adjoin A {x} from ha)
  let r := q %ₘ p
  have hu : aeval x r = a := (aeval_modByMonic_eq_self_of_root hm hr).trans hq
  have hn : p ≠ 1 := by
    intro hh
    rw [hh,map_one] at hr
    have hh' := congrArg φ hr
    rw [map_one,map_zero] at hh'
    exact one_ne_zero hh'
  have hf : r.map (φ.comp (algebraMap A R)) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      obtain ⟨g,hg,hx⟩ := ho i
      rw [← hx,← hg.polynomial,hu,he,map_zero]
    rw [← hd]
    exact lt_of_le_of_lt natDegree_map_le (natDegree_modByMonic_lt q hm hn)
  have hz : r = 0 := by
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    apply Subtype.ext
    apply h _ (r.coeff i).property
    have hh := congrArg (fun t : K[X] => t.coeff i) hf
    simp only [coeff_map,coeff_zero] at hh
    exact hh
  rw [hz,map_zero] at hu
  exact hu.symm

end Septic.CurveIndex
