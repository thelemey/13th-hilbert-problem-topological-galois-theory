import Septic.MotionsVeronese
import Septic.MotionsOrbitProjective

/-! Записка 61. §6. Однородные представления и образующие идеала проективного фактора. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}

theorem full_component {J : Type} {H : J → MvPolynomial (Fin n) k}
    (hd : 0 < D) (hh : ∀ j, (H j).IsHomogeneous D)
    (Q : MvPolynomial J k) (r : ℕ) :
    homogeneousComponent (D*r) (aeval H Q) = aeval H (homogeneousComponent r Q) := by
  by_cases hr : r ∈ range (Q.totalDegree + 1)
  · exact forms_component hd hh Q hr
  rw [mem_range] at hr
  rw [homogeneousComponent_eq_zero r Q (by omega),map_zero]
  rw [← sum_homogeneousComponent Q,map_sum,map_sum]
  apply sum_eq_zero
  intro l hl
  have he : D*r ≠ D*l := fun he => hr ((Nat.eq_of_mul_eq_mul_left hd he).symm ▸ mem_range.mp hl)
  rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous l Q).aeval H hh),if_neg he]

theorem GeneratesVeronese.present (hv : GeneratesVeronese G i D T)
    (hs : FullSystem G i D T) (hd : 0 < D) (hf : OrbitFixed G i P)
    (hp : P.IsHomogeneous (D*r)) :
    ∃ Q : MvPolynomial T k, Q.IsHomogeneous r ∧ aeval (fun t : T => t.val) Q = P := by
  have hm := hv r P hf hp
  have ht : (↑T : Set (MvPolynomial (Fin n) k)) = Set.range (fun t : T => t.val) := by
    ext x; simp
  rw [ht,Algebra.adjoin_range_eq_range_aeval] at hm
  obtain ⟨Q,hQ⟩ := hm
  change aeval (fun t : T => t.val) Q = P at hQ
  refine ⟨homogeneousComponent r Q,homogeneousComponent_isHomogeneous _ _,?_⟩
  rw [← full_component hd (fun t => (hs.1 t.property).2),hQ,homogeneousComponent_of_mem hp,if_pos rfl]

theorem FullSystem.equations (hs : FullSystem G i D T) (hd : 0 < D) :
    ∃ B, OrbitEquations T B :=
  finite_relations hd (fun p => (hs.1 p.property).2)

theorem FullSystem.substitute (hs : FullSystem G i D T) {Q : MvPolynomial T k}
    (hq : Q.IsHomogeneous r) :
    aeval (fun t : T => t.val) Q ∈ invForms k G i (D*r) := by
  refine ⟨fun g => ?_,hq.aeval _ (fun t => (hs.1 t.property).2)⟩
  rw [comp_aeval_apply]
  have he : (fun t : T => basedPull i g t.val) = (fun t : T => t.val) :=
    funext fun t => (hs.1 t.property).1 g
  rw [he]

end Septic.Motions
