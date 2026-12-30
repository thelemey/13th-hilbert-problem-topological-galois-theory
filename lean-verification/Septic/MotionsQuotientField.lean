import Septic.MotionsOrbitFieldCriterion
import Septic.MotionsProjectiveQuotient

/-! Записка 61. §6. Равенство полей орбитальных форм и полной системы, степень и размерность. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}
variable {B : Finset (MvPolynomial T k)} {p : T}
open IntermediateField

variable [Infinite k] [CharZero M] [IsAlgClosed M] [Infinite M]

theorem QuotientModel.field (h : QuotientModel G i e T B) (hx : Varies x)
    (hp : orbitValues T x p ≠ 0) (z : M) :
    z ∈ orbitField x p ↔ ∀ σ : M ≃ₐ[k] M, SameOrbit G x (σ ∘ x) → σ z = z :=
  orbit_field_criterion (fun _ hy => h.fiber hx hy) hx hp z

theorem QuotientModel.field_eq (h : QuotientModel G i e T B) (hs : OrbitCoordinates G i S)
    (hx : Varies x) (hp : orbitValues T x p ≠ 0) {q : S} (hq : orbitValues S x q ≠ 0) :
    orbitField x p = orbitField x q := by
  ext z
  exact (h.field hx hp z).trans (orbit_field_criterion
    (fun _ hy => hs.separate hx hy) hx hq z).symm

theorem QuotientModel.rank_eq (h : QuotientModel G i e T B) {l m : Fin n}
    (hx : x m ≠ x l) (hp : orbitValues T x p ≠ 0) :
    Septic.Motions.rank k (orbitRatios x p) = affRank k x l m := by
  obtain ⟨S,hs⟩ := orbit_coordinates k G i
  obtain ⟨q,hq⟩ := hs.base_free (show Varies x from ⟨l,m,hx⟩)
  have he := h.field_eq hs ⟨l,m,hx⟩ hp hq
  unfold orbitField at he
  apply Nat.cast_injective (R:=Cardinal)
  rw [← hs.rank_eq hx hq,cast_rank,cast_rank,he]

open Module

theorem QuotientModel.degree (h : QuotientModel G i e T B) {l m : Fin n}
    (hx : x m ≠ x l) (hp : orbitValues T x p ≠ 0) :
    let D := orbitField x p
    0 < finrank D (adjoin D (Set.range (normed x l m))) ∧
    finrank D (adjoin D (Set.range (normed x l m))) ≤ Fintype.card G := by
  obtain ⟨S,hs⟩ := orbit_coordinates k G i
  obtain ⟨q,hq⟩ := hs.base_free (show Varies x from ⟨l,m,hx⟩)
  rw [h.field_eq hs ⟨l,m,hx⟩ hp hq]
  exact hs.degree hx hq

end Septic.Motions
