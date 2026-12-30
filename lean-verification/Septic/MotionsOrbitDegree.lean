import Septic.MotionsOrbitConjugates
import Septic.CostOrbit

/-! Записка 61. §6. Степень поля размеченного аффинного класса над полем проективного образа ограничена порядком группы. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}
open IntermediateField
variable {p : S}

open Module

theorem OrbitCoordinates.degree [Infinite k] [CharZero M] [IsAlgClosed M] [Infinite M]
    (h : OrbitCoordinates G i S) {a b : Fin n} (hx : x b ≠ x a) (hp : orbitValues S x p ≠ 0) :
    let D := orbitField x p
    0 < finrank D (adjoin D (Set.range (normed x a b))) ∧
    finrank D (adjoin D (Set.range (normed x a b))) ≤ Fintype.card G := by
  let f (g : G) := normed (x ∘ g.val) a b
  choose q hq using fun z : Set.range f => z.property
  have hi : Function.Injective q := by
    intro z w he
    exact Subtype.ext ((hq z).symm.trans ((congrArg f he).trans (hq w)))
  exact Cost.orbit_degree (K:=orbitField x p) (P:=fun z => z ∈ Set.range f)
    (t:=normed x a b) ⟨q,hi⟩ (h.normed_conjugates hx hp)

theorem tower_trdeg (k D L : Type) [Field k] [Field D] [Field L] [Algebra k D]
    [Algebra D L] [Algebra k L] [IsScalarTower k D L] [FiniteDimensional D L] :
    Algebra.trdeg k D = Algebra.trdeg k L := by
  rw [← trdeg_add_eq k D (A:=L),trdeg_eq_zero (R:=D),add_zero]

theorem finite_trdeg (D : IntermediateField k M) (L : IntermediateField D M)
    [FiniteDimensional D L] : Algebra.trdeg k D = Algebra.trdeg k (L.restrictScalars k) := by
  exact tower_trdeg k D L

theorem OrbitCoordinates.rank_eq [Infinite k] [CharZero M] [IsAlgClosed M] [Infinite M]
    (h : OrbitCoordinates G i S) {a b : Fin n} (hx : x b ≠ x a) (hp : orbitValues S x p ≠ 0) :
    Septic.Motions.rank k (orbitRatios x p) = affRank k x a b := by
  let D := orbitField x p
  let L := adjoin D (Set.range (normed x a b))
  haveI : FiniteDimensional D L := finite_of_finrank_pos (h.degree hx hp).1
  have he : L.restrictScalars k = adjoin k (Set.range (normed x a b)) := by
    unfold L
    rw [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr (h.field_le hx p)]
  apply Nat.cast_injective (R:=Cardinal)
  rw [affRank,cast_rank,cast_rank,← he]
  exact finite_trdeg D L

end Septic.Motions
