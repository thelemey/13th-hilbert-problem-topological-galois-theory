import Septic.DiagramSeven
import Septic.CurveFreedom

/-! Записка 48, §3. Умножаем строки на Tᵢ(tᵢ−q)⁴ и убираем
общие ненулевые множители. Остаются пять однородных мономов и
два столбца скоростей. Непустоту открытого условия проверяем
по модулю 11 с явной обратной матрицей. -/
namespace Septic
variable {R S : Type} [CommRing R] [CommRing S] {M : Type} [Field M]
    {t b : Label → M} {p q : M}

def speedBlock (t b : Label → R) (p q : R) : Matrix Label Label R :=
  Matrix.of fun i j =>
    if j.val < 5 then (t i - p)^j.val * (t i - q)^(4-j.val)
    else if j.val = 5 then b i*(t i - p)^2 else b i*(t i - q)^2

theorem speed_det_map (φ : R →+* S) (t b : Label → R) (p q : R) :
    φ (speedBlock t b p q).det = (speedBlock (φ ∘ t) (φ ∘ b) (φ p) (φ q)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,speedBlock,Matrix.of_apply,
    Function.comp_apply]
  split_ifs <;> simp

namespace SpeedSample

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def values (R : Type) [CommRing R] : Label → R := fun i => i.val
def speeds (R : Type) [CommRing R] : Label → R := fun i => if i.val < 2 then 1 else 0
def block (R : Type) [CommRing R] := speedBlock (values R) (speeds R) 0 1

def inverse : Matrix Label Label (ZMod 11) :=
  Matrix.of ![![0,0,4,4,1,9,5],![0,0,1,9,6,0,2],![0,0,5,5,7,6,5],
    ![0,0,2,1,1,10,4],![0,0,5,1,10,6,1],![0,1,6,10,1,5,10],![1,0,7,7,10,2,6]]

theorem sample_inverse : inverse * block (ZMod 11) = 1 := by
  ext i j
  exact (show ∀ i j, (inverse * block (ZMod 11)) i j =
    (1 : Matrix Label Label (ZMod 11)) i j by decide +kernel) i j

theorem map_block (φ : R →+* S) : φ (block R).det = (block S).det := by
  rw [block,speed_det_map,map_zero,map_one]
  have hv : φ ∘ values R = values S := by funext i; simp [values]
  have hb : φ ∘ speeds R = speeds S := by
    funext i
    by_cases h : i.val < 2 <;> simp [speeds,h]
  rw [hv,hb,block]

theorem block_nonzero (M : Type) [Field M] [CharZero M] : (block M).det ≠ 0 := by
  have hn : (block ℤ).det ≠ 0 := by
    intro he
    apply Matrix.det_ne_zero_of_left_inverse sample_inverse
    rw [← map_block (Int.castRingHom (ZMod 11)),he,map_zero]
  rw [← map_block (Int.castRingHom M)]
  exact (map_ne_zero_iff _ (Int.cast_injective (α := M))).mpr hn

end SpeedSample
end Septic
