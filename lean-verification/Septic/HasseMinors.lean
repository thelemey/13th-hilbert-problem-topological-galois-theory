import Septic.HassePowers

/-! Записка 55. §5. Миноры размеров 2 и 4 с положительными целочисленными представителями знаков. Индексы занимают по три бита. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {R S : Type} [CommSemiring R] [CommSemiring S]

def pairMinor (t : R) (a b i j : ℕ) :=
  entry t a i * entry t b j + 16 * (entry t a j * entry t b i)

def fourMinor (t : R) (a b c d i j l m : ℕ) :=
  pairMinor t a b i j * pairMinor t c d l m +
    16 * (pairMinor t a b i l * pairMinor t c d j m) +
    pairMinor t a b i m * pairMinor t c d j l +
    pairMinor t a b j l * pairMinor t c d i m +
    16 * (pairMinor t a b j m * pairMinor t c d i l) +
    pairMinor t a b l m * pairMinor t c d i j

def slot (I r : ℕ) := digit 3 I r

def minor (four : Bool) (t : R) (J I : ℕ) :=
  if four then
    fourMinor t (slot J 0) (slot J 1) (slot J 2) (slot J 3)
      (slot I 0) (slot I 1) (slot I 2) (slot I 3)
  else pairMinor t (slot J 0) (slot J 1) (slot I 0) (slot I 1)

theorem map_pairMinor (φ : R →+* S) (t : R) (a b i j : ℕ) :
    φ (pairMinor t a b i j) = pairMinor (φ t) a b i j := by
  simp only [pairMinor,map_entry,map_add,map_mul,map_ofNat]

theorem map_fourMinor (φ : R →+* S) (t : R) (a b c d i j l m : ℕ) :
    φ (fourMinor t a b c d i j l m) = fourMinor (φ t) a b c d i j l m := by
  simp only [fourMinor,map_pairMinor,map_add,map_mul,map_ofNat]

theorem map_minor (φ : R →+* S) (four : Bool) (t : R) (J I : ℕ) :
    φ (minor four t J I) = minor four (φ t) J I := by
  cases four <;> simp [minor,map_pairMinor,map_fourMinor]

theorem eval_minor (four : Bool) (B J I : ℕ) :
    (minor four (X:ℕ[X]) J I).eval B = minor four B J I := by
  simpa only [coe_evalRingHom,eval_X] using map_minor (evalRingHom B) four X J I

def minorCoeff (four : Bool) (J I n : ℕ) := digit 512 (minor four (2^512:ℕ) J I) n % 17

theorem minorCoeff_eq (four : Bool) (J I n : ℕ) (h : minor four 1 J I < (2:ℕ)^512) :
    minorCoeff four J I n = (minor four (X:ℕ[X]) J I).coeff n % 17 := by
  rw [← eval_minor] at h
  rw [minorCoeff,← eval_minor,digits_of_eval_lt h]

end Septic.HasseWitt
