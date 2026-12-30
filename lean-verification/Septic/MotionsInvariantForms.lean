import Septic.MotionsOrbitStep

/-! Записка 61. §6. Конечная полная система инвариантных форм заданной степени. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}

def invForms (k : Type) [Field k] (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (a : ℕ) :
    Set (MvPolynomial (Fin n) k) := {P | OrbitFixed G i P ∧ P.IsHomogeneous a}

def FullSystem (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (a : ℕ)
    (S : Finset (MvPolynomial (Fin n) k)) : Prop :=
  (↑S : Set (MvPolynomial (Fin n) k)) ⊆ invForms k G i a ∧ invForms k G i a ⊆ ↑(Submodule.span k (↑S : Set (MvPolynomial (Fin n) k)))

theorem full_system (k : Type) [Field k] (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (a : ℕ) : ∃ S : Finset (MvPolynomial (Fin n) k), FullSystem G i a S := by
  let V := Submodule.span k (invForms k G i a)
  have he : V ≤ restrictTotalDegree (Fin n) k a :=
    Submodule.span_le.mpr (fun _ hp => (mem_restrictTotalDegree _ _ _).mpr hp.2.totalDegree_le)
  have hf : Module.Finite k V :=
    Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)
  obtain ⟨S,hS,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Module.Finite.iff_fg.mp hf)
  exact ⟨S,hS,fun p hp => h ▸ (Submodule.subset_span hp :
    p ∈ Submodule.span k (invForms k G i a))⟩

theorem FullSystem.mem (h : FullSystem G i a S) (hp : OrbitFixed G i P)
    (hd : P.IsHomogeneous a) : P ∈ Algebra.adjoin k (↑S : Set (MvPolynomial (Fin n) k)) := by
  have he : Submodule.span k (↑S : Set (MvPolynomial (Fin n) k)) ≤ (Algebra.adjoin k (↑S : Set (MvPolynomial (Fin n) k))).toSubmodule :=
    Submodule.span_le.mpr (fun _ hP => Algebra.subset_adjoin hP)
  exact he (h.2 ⟨hp,hd⟩)

theorem OrbitFixed.pow (hp : OrbitFixed G i P) (a : ℕ) : OrbitFixed G i (P^a) :=
  fun g => by rw [map_pow,hp g]

theorem fixed_one (k : Type) [Field k] (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    OrbitFixed G i (1 : MvPolynomial (Fin n) k) := fun _ => map_one _

end Septic.Motions
