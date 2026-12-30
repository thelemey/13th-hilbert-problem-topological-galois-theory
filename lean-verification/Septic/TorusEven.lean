import Septic.TorusBlocks
import Septic.TorusWeight
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 57. §2. Чётность сдвигов на блоках из четырёх корней и корень дискриминанта. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {d m t : ℕ}

open Equiv

theorem even_shift (b : Bits 2) : Perm.sign (Equiv.addRight b) = 1 := by
  let f : Perm (ZMod 2) := Equiv.addRight (b 0)
  let g : Perm (ZMod 2) := Equiv.addRight (b 1)
  let h := (prodCongrLeft (fun _ : ZMod 2 => f)).trans (prodCongrRight (fun _ : ZMod 2 => g))
  have hs : Perm.sign (Equiv.addRight b) = Perm.sign h :=
    Perm.sign_eq_sign_of_equiv _ _ (finTwoArrowEquiv (ZMod 2)) fun _ => rfl
  have he (a : ℤˣ) : a^2 = 1 := by
    rcases Int.units_eq_one_or a with h|h <;> simp [h]
  rw [hs]
  unfold h
  rw [Perm.sign_trans,Perm.sign_prodCongrRight,Perm.sign_prodCongrLeft]
  simp [ZMod.card,he]

theorem even_translate (e : Fin n ≃ Layout m 2 t) (b : Fin m → Bits 2) :
    (translate e b).sign = 1 := by
  simp [translate_sign,even_shift]

noncomputable def orientation (n : ℕ) : Weight n where
  eval z := (Matrix.vandermonde z).det
  natural := by
    intro M N _ _ f z
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.vandermonde_apply]

theorem orientation_even (x : Fin n → Ω) (g : Perm (Fin n)) (hg : g.sign = 1) :
    (orientation n).eval (x ∘ g) = (orientation n).eval x := by
  have he : Matrix.vandermonde (x ∘ g) = (Matrix.vandermonde x).submatrix g id := by
    ext i j
    rfl
  change (Matrix.vandermonde (x ∘ g)).det = (Matrix.vandermonde x).det
  rw [he,Matrix.det_permute,hg]
  simp

theorem orientation_square (x : Fin n → Ω) :
    (orientation n).eval x ^ 2 = ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i)^2 := by
  simp only [orientation,Matrix.det_vandermonde,prod_pow]

end Septic.Torus
