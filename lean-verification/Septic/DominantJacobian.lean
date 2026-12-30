import Septic.DominantLift
import Septic.DifferentialCriterion
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 61, §6. Критерий независимости для значений с дополнительными
параметрами. Определитель проверяется при нулевых значениях параметров. -/
namespace Septic.Dominant
open MvPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n : ℕ}

theorem independent_of_det [CharZero k] {B : Type} [CommRing B] [IsDomain B]
    [Algebra k B] (D : Fin n → Derivation k B B) (v : Fin n → B)
    (h : (Matrix.of fun i j => D j (v i)).det ≠ 0) : AlgebraicIndependent k v := by
  let F := FractionRing B
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let φ := IsScalarTower.toAlgHom k B F
  have hi : Function.Injective φ := IsFractionRing.injective B F
  have hs : ∀ z : F, ∃ p q : B, z = φ p / φ q := by
    intro z
    obtain ⟨p,q,_,he⟩ := IsFractionRing.div_surjective (A := B) z
    exact ⟨p,q,he.symm⟩
  choose d hd using fun j => Fraction.extend φ (D j) hi hs
  apply AlgebraicIndependent.of_comp φ
  apply (wedge_ne_iff_independent k _).mp
  intro hz
  have hh := wedge_det d (φ ∘ v)
  rw [hz,map_zero] at hh
  have he : φ.mapMatrix (Matrix.of fun i j => D j (v i)) =
      Matrix.of (fun i j => d j ((φ ∘ v) i)) := by
    ext i j
    exact (hd j (v i)).symm
  apply h
  apply hi
  rw [map_zero,AlgHom.map_det,he,← hh]

theorem independent [CharZero k] (x : Fin n → M) (q : Fin n → Fin n → M)
    (D : Fin n → Derivation k M M) (hv : ∀ i j, D j (x i) + q j i = if i = j then 1 else 0) :
    AlgebraicIndependent k (point x q) := by
  apply independent_of_det (fun j => lift (D j) j)
  let φ := (constantCoeff : A n M →+* M)
  let J := Matrix.of fun i j => lift (D j) j (point x q i)
  have he : φ.mapMatrix J = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact (origin (D j) x q i j).trans (hv i j)
  intro hz
  have hh : φ J.det = 0 := by rw [show J.det = 0 from hz,map_zero]
  rw [RingHom.map_det,he,Matrix.det_one] at hh
  exact one_ne_zero hh

end Septic.Dominant
