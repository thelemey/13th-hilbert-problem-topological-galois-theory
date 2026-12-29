import Septic.HasseCodes
import Septic.HasseMinorFormula
import Septic.HasseRemainder

/-! Записка 55. §5. Сертифицированное извлечение члена формулы (5) над любым полем характеристики 17. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {k : Type} [Field k] [CharP k 17]

theorem minor_polynomial (k : Type) [Field k] [CharP k 17] (four : Bool) (J I : ℕ) :
    (minor four (X:ℕ[X]) J I).map (Nat.castRingHom k) =
      (block X J I (exteriorSize four)).det := by
  have hs : (16:k[X]) = -1 := by
    simpa only [map_ofNat,map_neg,map_one] using congrArg (C : k →+* k[X]) (sixteen k)
  rw [← minor_formula hs]
  simpa only [coe_mapRingHom,map_X] using map_minor (mapRingHom (Nat.castRingHom k)) four X J I

theorem cast_coeff (k : Type) [Field k] [CharP k 17] (four : Bool) (J I n : ℕ)
    (h : minor four 1 J I < (2:ℕ)^512) :
    (minorCoeff four J I n : k) = (block X J I (exteriorSize four)).det.coeff n := by
  rw [minorCoeff_eq four J I n h,← minor_polynomial k,coeff_map]
  exact (CharP.natCast_eq_natCast_mod k 17 _).symm

noncomputable def formula (k : Type) [Field k] (four : Bool) (row col : ℕ) : k :=
  if level row ≤ 17 * level col then
    (block X (subsetCode row) (subsetCode col) (exteriorSize four)).det.coeff
      (17 * level col - level row)
  else 0

theorem cast_number (k : Type) [Field k] [CharP k 17] (four : Bool) (row col : ℕ)
    (h : minor four (1:ℕ) (subsetCode row) (subsetCode col) < 2^512) :
    (number four row col : k) = formula k four row col := by
  unfold number formula
  split
  · exact cast_coeff k _ _ _ _ h
  · exact Nat.cast_zero

noncomputable def hasse (k : Type) [Field k] (four : Bool) (data n : ℕ) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => formula k four (codeAt data i.val) (codeAt data j.val)

theorem hasse_entry {four : Bool} {data n : ℕ} (h : noCarry four data n = true)
    (i j : Fin n) : hasse k four data n i j =
      (number four (codeAt data i.val) (codeAt data j.val) : k) :=
  (cast_number k _ _ _ (noCarry_bound h i j)).symm

end Septic.HasseWitt
