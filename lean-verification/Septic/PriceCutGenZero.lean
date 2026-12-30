import Septic.CostOrbit
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 58. §3. Конечность координат на собственном замкнутом подмножестве кривой. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A] {z : A}
open Polynomial

theorem eliminate (ht : Algebra.trdeg k A ≤ 1) (hz : z ≠ 0) (w : A) :
    ∃ p : k[X], p ≠ 0 ∧ z ∣ aeval w p := by
  by_cases hw : IsAlgebraic k w
  · obtain ⟨p,hp,he⟩ := hw
    exact ⟨p,hp,he.symm ▸ dvd_zero z⟩
  let x : Unit → A := fun _ => w
  have hi : AlgebraicIndependent k x := algebraicIndependent_unique_type_iff.mpr hw
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using ht)
  let B := Algebra.adjoin k (Set.range x)
  have he : IsAlgebraic B z := hb.isAlgebraic.1 _
  obtain ⟨a,ha,hd⟩ := he.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hz)
  have hl : B ≤ (aeval w : k[X] →ₐ[k] A).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨_,rfl⟩
    exact ⟨X,aeval_X w⟩
  obtain ⟨p,hp⟩ := hl a.property
  refine ⟨p,?_,?_⟩
  · rintro rfl
    exact ha (Subtype.ext (hp.symm.trans (map_zero _)))
  change aeval w p = a.val at hp
  rw [hp]
  exact hd

theorem finite_values (M : Type) [Field M] [Algebra k M] (ht : Algebra.trdeg k A ≤ 1)
    (hz : z ≠ 0) (w : A) :
    Set.Finite {y : M | ∃ f : A →ₐ[k] M, f z = 0 ∧ f w = y} := by
  obtain ⟨p,hp,r,hr⟩ := eliminate ht hz w
  apply (p.rootSet_finite M).subset
  rintro _ ⟨f,hf,rfl⟩
  apply mem_rootSet'.mpr
  exact ⟨Polynomial.map_ne_zero hp,by rw [aeval_algHom_apply,hr,map_mul,hf,zero_mul]⟩

theorem finite_zeros (M : Type) [Field M] [Algebra k M] (ht : Algebra.trdeg k A ≤ 1)
    (hz : z ≠ 0) (w : Fin n → A) :
    Set.Finite {x : Fin n → M | ∃ f : A →ₐ[k] M, f z = 0 ∧ f ∘ w = x} := by
  let S (i : Fin n) := {y : M | ∃ f : A →ₐ[k] M, f z = 0 ∧ f (w i) = y}
  have hh : ∀ i, (S i).Finite := fun i => finite_values M ht hz _
  letI : ∀ i, Finite (S i) := fun i => (hh i).to_subtype
  apply (Set.finite_range (fun b : ∀ i, S i => fun i => (b i).val)).subset
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨fun i => ⟨f (w i),f,hf,rfl⟩,rfl⟩

end CutGen

end Septic.Price
