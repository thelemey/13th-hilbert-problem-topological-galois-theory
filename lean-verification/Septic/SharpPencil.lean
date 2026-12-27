import Septic.SharpRows

/-! Записка 41, §12. Базис ядра без знаменателей. Оба вектора
домножены на b+c, чтобы разрешить специализацию в кольце. -/
namespace Septic.Sharp

variable {R : Type} [CommRing R]

def pencil (a b c s t : R) : Mat3 R :=
  let u := (b+c)*s
  let v := (b+c)*t
  let h := -u-(2-a)*v
  let l := (1+a+b)*s+(-a^2-a*b+a+2*b-c+1)*t
  let j := -(2-a)*l-u-(-2*a-b+2)*v
  let i := -(-2*a-b+2)*h-(-a-2*b-c)*l-(-b-2*c-1)*v
  let g := -(-2*b-c)*h-(-b-2*c-1)*l-u-(-c-1)*v
  let d := -(-2*c-1)*h-j-(-c-1)*l+v
  !![-i+h+l,i,h; d,j,l; g,u,v]

theorem pencil_map {S : Type} [CommRing S] (φ : R →+* S) (a b c s t : R) :
    φ.mapMatrix (pencil a b c s t) = pencil (φ a) (φ b) (φ c) (φ s) (φ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pencil,map_ofNat]

set_option maxHeartbeats 650000 in
theorem pencil_rows (a b c s t : R) : rows a b c (pencil a b c s t) = 0 := by
  funext i
  fin_cases i <;> simp [pencil,rows] <;> ring

theorem rows_sub_smul (a b c s : R) (U V : Mat3 R) :
    rows a b c (U-s • V) = rows a b c U - s • rows a b c V := by
  funext i
  fin_cases i <;> simp [rows,Matrix.smul_apply] <;> ring

variable {E : Type} [Field E] {a b c : E} {U : Mat3 E}

theorem first_seven (hn : b+c ≠ 0) (h : rows a b c U = 0)
    (hs : U 2 1 = 0) (ht : U 2 2 = 0) : U = 0 := by
  have he (i : Fin 7) : rows a b c U i = 0 := congrFun h i
  have h₆ := he 6
  have h₅ := he 5
  have h₄ := he 4
  have h₃ := he 3
  have h₂ := he 2
  have h₁ := he 1
  have h₀ := he 0
  simp [rows,hs,ht] at h₆ h₅ h₄ h₃ h₂ h₁ h₀
  have hl : U 1 2 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h₄ - h₃ - h₅ - (a+b)*h₆
  simp [hl,h₆] at h₅ h₃ h₂
  simp [hl,h₆,h₅,h₃] at h₁ h₀
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂,h₃,h₅,h₆,hs,ht,hl]

theorem pencil_spans (hn : b+c ≠ 0) (h : rows a b c U = 0) :
    U = (U 2 1/(b+c)) • pencil a b c 1 0 + (U 2 2/(b+c)) • pencil a b c 0 1 := by
  rw [← sub_eq_zero,← sub_sub]
  apply first_seven (a := a) hn
  · rw [rows_sub_smul,rows_sub_smul,h,pencil_rows,pencil_rows,smul_zero,smul_zero,
      sub_zero,sub_zero]
  · simp [pencil,div_mul_cancel₀ _ hn]
  · simp [pencil,div_mul_cancel₀ _ hn]

end Septic.Sharp
