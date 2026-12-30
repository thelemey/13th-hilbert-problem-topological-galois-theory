import Septic.QuarticMotionSetting

/-! Записка 62. §8. Поле размеченных корней уже содержит ориентированную базу. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

open IntermediateField Finset
variable {a b z : M}

theorem coefficients_inside (k : Type) [Field k] [Algebra k M] (x : Label → M) (n : ℕ) :
    (sevenPolynomial x).coeff n ∈ labelField k x := by
  let L := labelField k x
  let t (i : Label) : L := ⟨x i,subset_adjoin k _ (Set.mem_range_self i)⟩
  have he : (sevenPolynomial t).map L.val.toRingHom = sevenPolynomial x := by
    simp [sevenPolynomial,pointsPolynomial,Polynomial.map_prod,t]
  rw [← he,coeff_map]
  exact ((sevenPolynomial t).coeff n).property

theorem marked_field (k : Type) [Field k] [Algebra k M] (hx : RootLabels a b z x) :
    (septicField k a b z x).restrictScalars k = labelField k x := by
  let L := labelField k x
  let t (i : Label) : L := ⟨x i,subset_adjoin k _ (Set.mem_range_self i)⟩
  have hd : delta x ∈ L := by
    have hh : L.val (delta t) = delta x := map_delta L.val.toRingHom t
    rw [← hh]
    exact (delta t).property
  have hm := coefficients_inside k x
  simp only [septic_product hx] at hm
  have h₃ := hm 3
  have h₂ := hm 2
  have h₁ := hm 1
  norm_num [septic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one] at h₃ h₂ h₁
  rw [septicField,labelField,restrictScalars_adjoin_eq_sup]
  apply sup_eq_right.mpr
  apply adjoin_le_iff.mpr
  apply Set.insert_subset hd
  rintro _ ⟨j,rfl⟩
  fin_cases j
  · exact h₃
  · exact h₂
  exact h₁

end Septic.QuarticMotion
