import Septic.MotionsImageProduct

/-! Записка 61. §8. Однородная матрица Вандермонда и точный знаменатель дискриминанта дроби. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

section
variable {R S : Type} [CommRing R] [CommRing S]

noncomputable def homogeneousMatrix (p q : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => p i ^ j.val * q i ^ (n-1-j.val)

noncomputable def topDelta (p q : Fin n → R) : R := (homogeneousMatrix p q).det ^ 2

noncomputable def bottomDelta (q : Fin n → R) : R := (∏ i, q i ^ (n-1))^2

theorem map_topDelta (g : R →+* S) (p q : Fin n → R) :
    g (topDelta p q) = topDelta (g ∘ p) (g ∘ q) := by
  rw [topDelta,map_pow,RingHom.map_det,topDelta]
  congr 2
  ext i j
  simp [homogeneousMatrix]

theorem map_bottomDelta (g : R →+* S) (q : Fin n → R) :
    g (bottomDelta q) = bottomDelta (g ∘ q) := by
  simp only [bottomDelta,map_pow,_root_.map_prod,Function.comp_apply]

theorem permute_topDelta (e : Equiv.Perm (Fin n)) (p q : Fin n → R) :
    topDelta (p ∘ e) (q ∘ e) = topDelta p q := by
  have he : homogeneousMatrix (p ∘ e) (q ∘ e) = (homogeneousMatrix p q).submatrix e id := by
    ext i j
    rfl
  rw [topDelta,topDelta,he,Matrix.det_permute,mul_pow]
  rcases Int.units_eq_one_or e.sign with h|h <;> simp [h]

theorem permute_bottomDelta (e : Equiv.Perm (Fin n)) (q : Fin n → R) :
    bottomDelta (q ∘ e) = bottomDelta q :=
  congrArg (fun x : R => x^2) (Equiv.prod_comp e (fun i => q i ^ (n-1)))

end

theorem bottom_ne {q : Fin n → M} (h : ∀ i, q i ≠ 0) : bottomDelta q ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i))

theorem top_factor (p q : Fin n → M) (hq : ∀ i, q i ≠ 0) :
    topDelta p q = squareDelta (fun i => p i / q i) * bottomDelta q := by
  let v := fun i => p i / q i
  have he : homogeneousMatrix p q =
      Matrix.of fun i j => q i ^ (n-1) * Matrix.vandermonde v i j := by
    ext i j
    simp only [homogeneousMatrix,Matrix.of_apply,Matrix.vandermonde_apply,v,div_pow]
    rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ (hq i)),mul_assoc,← pow_add,
      Nat.sub_add_cancel (show j.val ≤ n-1 by omega),mul_comm]
  rw [topDelta,he,Matrix.det_mul_column,mul_pow,mul_comm]
  rfl

end Septic.Motions
