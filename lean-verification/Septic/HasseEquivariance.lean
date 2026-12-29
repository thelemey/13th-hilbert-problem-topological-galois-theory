import Septic.HassePairings
import Septic.HasseProjection

/-! Записка 55. §3. Перестановка меток действует на вторую свёртку с дополнительным знаком. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}
open Matrix IntermediateField
open scoped IntermediateField
variable {t : M} {z : Label → M} {four : Bool}

def characterSign (M : Type) [Field M] (four : Bool) (g : Perm Label) : M :=
  if four then (g.sign : M) else 1

theorem character_square (M : Type) [Field M] (four : Bool) (g : Perm Label) :
    characterSign M four g * characterSign M four g = 1 := by
  rcases Int.units_eq_one_or g.sign with he|he <;> cases four <;> simp [characterSign,he]

theorem permute_full (g : Perm Label) (i j : Label) (v : Fin 4 → Label → M) :
    fullRows i j (fun a l => v a (g l)) = (fullRows (g i) (g j) v).submatrix id g := by
  ext a b
  fin_cases a <;> simp [fullRows,unitRow,g.injective.eq_iff]

theorem det_permuted {A B : Matrix Label Label M} {g : Perm Label}
    (h : A = B.submatrix id g) : A.det = characterSign M true g * B.det := by
  rw [h,det_permute']
  rfl

theorem permute_kernel (g : Perm Label) (i j : Label) (four : Bool)
    (v : Positions four → Label → M) :
    kernelMinor M i j four (fun a l => v a (g l)) =
      characterSign M four g * kernelMinor M (g i) (g j) four v := by
  cases four
  · rw [kernel_pair,kernel_pair,characterSign,if_neg (by decide),one_mul]
  rw [kernel_full,kernel_full]
  exact det_permuted (permute_full g i j v)

theorem map_columns (g : Perm Label) (hp : ∀ i, ρ g (z i) = z (g i))
    (I : Parts four) (i j : Label) :
    ρ g (kernelMinor M i j four (columns z I)) =
      characterSign M four g * kernelMinor M (g i) (g j) four (columns z I) := by
  refine (kernel_natural (ρ g).toRingEquiv.toRingHom i j four (columns z I)).trans ?_
  have he : (fun a l => (ρ g).toRingEquiv.toRingHom (columns z I a l)) =
      fun a l => columns z I a (g l) := by
    funext a l
    change ρ g (z l ^ part I a) = _
    rw [map_pow,hp];rfl
  rw [he,permute_kernel]

def Equivariant (ρ : Perm Label →* (M ≃ₐ[k] M)) (W : Label → Label → M)
    (four : Bool) := ∀ (g : Perm Label) i j, ρ g (W i j) = characterSign M four g * W (g i) (g j)

theorem contraction_fixed (hw : Equivariant ρ W four)
    (g : Perm Label) (hp : ∀ i, ρ g (z i) = z (g i)) (I : Parts four) :
    ρ g (contraction W four (columns z I)) = contraction W four (columns z I) := by
  let p := fun i j => W i j * kernelMinor M i j four (columns z I)
  rw [contraction_apply,map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp g (fun i => ∑ j, p i j))
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp g (p (g i)))
  apply sum_congr rfl
  intro j _
  rw [map_mul,hw g,map_columns g hp,mul_mul_mul_comm,character_square,one_mul]

end Septic.HasseWitt
