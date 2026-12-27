import Septic.SharpDet

/-! Записка 41, §12. Ненулевая особая связь даёт корень
монической кубики. Ненулевой старший коэффициент исключает точку
на бесконечности проективного пучка. -/
namespace Septic.Sharp

variable {F : Type} [Field F]

theorem singular_parameter {U V W : Mat3 F} {s t : F}
    (hv : detA U V ≠ 0) (hw : W = s • U + t • V) (hn : W ≠ 0) (hz : W.det = 0) :
    ∃ r : F, (U+r • V).det = 0 := by
  have hs : s ≠ 0 := by
    intro he
    rw [he,zero_smul,zero_add] at hw
    have ht : t ≠ 0 := by intro hh; apply hn; rw [hw,hh,zero_smul]
    rw [hw,Matrix.det_smul] at hz
    exact mul_ne_zero (pow_ne_zero _ ht) (right_ne_zero_of_mul hv) hz
  have he : W = s • (U+(t/s) • V) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hs,hw]
  rw [he,Matrix.det_smul] at hz
  exact ⟨t/s,(mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)⟩

theorem singular_root {a b c : F} {W : Mat3 F}
    (hbc : b+c ≠ 0) (h : rows a b c W = 0) (hn : W ≠ 0) (hz : W.det = 0) :
    let U := pencil a b c 1 0
    let V := pencil a b c 0 1
    detA U V ≠ 0 → ∃ z, monicValue (detB U V) (detC U V*detA U V)
      (detD U V*detA U V^2) z = 0 := by
  intro U V hv
  obtain ⟨r,hr⟩ := singular_parameter hv (pencil_spans hbc h) hn hz
  have he : detA U V*r^3 + detB U V*r^2 + detC U V*r + detD U V = 0 := by
    exact (det_pencil U V r).symm.trans (by rw [hr,mul_zero])
  refine ⟨detA U V*r,?_⟩
  unfold monicValue
  linear_combination detA U V^2 * he

theorem singular_root_map {R : Type} [CommRing R] (ψ : R →+* F) {a b c : R} {W : Mat3 F}
    (hbc : ψ b+ψ c ≠ 0) (h : rows (ψ a) (ψ b) (ψ c) W = 0) (hn : W ≠ 0) (hz : W.det = 0) :
    let U := pencil a b c 1 0
    let V := pencil a b c 0 1
    ψ (detA U V) ≠ 0 → ∃ z, monicValue (ψ (detB U V)) (ψ (detC U V*detA U V))
      (ψ (detD U V*detA U V^2)) z = 0 := by
  intro U V
  have hh := coeffs_map ψ U V
  simp only [U,V,pencil_map,map_zero,map_one] at hh
  rw [map_mul,map_mul,map_pow,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  exact singular_root hbc h hn hz

end Septic.Sharp
