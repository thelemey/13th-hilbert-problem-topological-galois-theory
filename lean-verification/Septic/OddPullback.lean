import Septic.WronskianDegree
import Septic.ClearSquare
import Septic.DifferentialBasis

/-! Записка 49, §7. Рациональная карта (x,y) ↦ (r(x),y t(x))
между двумя гладкими короткими моделями умножает инвариантный
дифференциал на ненулевую константу. -/
namespace Septic.Deformation
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    [CharZero F] [IsAlgClosed F] {u v : F} {x y r s : M}

theorem scalar_wr (h₀ : v ≠ 0) (h₁ : v+1 ≠ 0) {P Q R : F[X]}
    (hc : IsCoprime P Q) (hr : R ≠ 0) (hw : wr P Q ≠ 0)
    (he : cubic u * R^2 = binary v P Q) : ∃ c : F, c ≠ 0 ∧ wr P Q = C c * R := by
  obtain ⟨A,hA⟩ := wr_divisible h₀ h₁ hc he
  have hn : A ≠ 0 := fun h => hw (by rw [hA,h,mul_zero])
  have hd := wr_bound h₀ h₁ hr hw he
  rw [hA,natDegree_mul hr hn] at hd
  have ha := eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)
  exact ⟨A.coeff 0,fun h => hn (ha.trans (by rw [h,map_zero])),by rw [hA,← ha,mul_comm]⟩

theorem odd_pullback (hx : Transcendental F x)
    (hy : y ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (hu' : u+1 ≠ 0) (hv : v ≠ 0) (hv' : v+1 ≠ 0)
    (ha : y^2 = aeval x (cubic u)) (hb : s^2 = aeval r (cubic v))
    (hr : r ∈ F⟮x⟯) (ht : s/y ∈ F⟮x⟯) (D : Derivation F M M)
    (hd : D x = y) (hn : D r ≠ 0) : ∃ c : F, c ≠ 0 ∧ D r = algebraMap F M c * s := by
  obtain ⟨P,Q,hq,hc,h⟩ := reduced hx hr
  have hQ := (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr hq
  let t := s/y * (aeval x Q)^2
  have ht' : t ∈ F⟮x⟯ := by
    have hh : aeval x Q ∈ F⟮x⟯ := (mem_adjoin_simple_iff F _).mpr ⟨Q,1,by simp⟩
    exact F⟮x⟯.mul_mem ht (by rw [sq]; exact F⟮x⟯.mul_mem hh hh)
  have he : aeval x (cubic u)*t^2 = aeval x (binary v P Q) := by
    unfold t
    rw [← ha,mul_pow,div_pow,hb,← h]
    simp only [cubic,binary,map_pow,map_mul,map_add,aeval_X,aeval_C]
    field_simp
  obtain ⟨R,hR,hb'⟩ := clear_square hu hu' hx ht' he
  have hr' : R ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hR
    exact mul_ne_zero (div_ne_zero hs hy) (pow_ne_zero 2 hQ) hR.symm
  have hD : D r * (aeval x Q)^2 = aeval x (wr P Q)*y := by
    rw [← h,D.leibniz_div,Derivation.map_aeval,Derivation.map_aeval,hd]
    simp only [smul_eq_mul,wr,map_sub,map_mul]
    field_simp
  have hw : wr P Q ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at hD
    exact mul_ne_zero hn (pow_ne_zero 2 hQ) hD
  obtain ⟨c,hc',hW⟩ := scalar_wr hv hv' hc hr' hw hb'
  refine ⟨c,hc',mul_right_cancel₀ (pow_ne_zero 2 hQ) ?_⟩
  rw [hD,hW,map_mul,aeval_C,hR]
  unfold t
  field_simp

end Septic.Deformation
