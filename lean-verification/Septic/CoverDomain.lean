import Septic.CoverMaps
import Septic.ArrowIdentity

/-! Записка 47. Рациональные карты определены над дополнением
конечного множества на первой прямой, и это дополнение непусто. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {A : Form M} {x t r : M}
open Polynomial

theorem square_den (w : Row R) : jDen (convolution w w) = 0 := by
  let d := w 1 ^ 2 - 4*w 0*w 2
  have hi : invariantI (convolution w w) = d^2 := by simp [invariantI,convolution,d]; ring
  have hj : invariantJ (convolution w w) = -2*d^3 := by simp [invariantJ,convolution,d]; ring
  rw [jDen,hi,hj]
  ring

theorem last_column_nonzero (h : jDen (branchQuartic A) ≠ 0) : columnPolynomial A 2 ≠ 0 := by
  intro he
  have h₀ := congrArg (fun p : M[X] => p.coeff 0) he
  have h₁ := congrArg (fun p : M[X] => p.coeff 1) he
  have h₂ := congrArg (fun p : M[X] => p.coeff 2) he
  simp [columnPolynomial,coeff_C_mul,coeff_X_pow] at h₀ h₁ h₂
  have hh : branchQuartic A = convolution (transpose A 1) (transpose A 1) := by
    funext l
    fin_cases l <;> simp [branchQuartic,convolution,transpose,h₀,h₁,h₂]
  exact h (hh.symm ▸ square_den _)

theorem finite_bad_x (h : jDen (branchQuartic A) ≠ 0) (r : M) :
    {x : M | x-r = 0 ∨ specialize A x 2 = 0}.Finite := by
  classical
  refine ((Set.finite_singleton r).union (columnPolynomial A 2).roots.toFinset.finite_toSet).subset ?_
  rintro x (hx|hx)
  · exact Or.inl (sub_eq_zero.mp hx)
  · apply Or.inr
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (last_column_nonzero h)]
    simpa [IsRoot,columnPolynomial,quad,specialize,transpose] using hx

theorem diagram_open_nonempty [CharZero M] [IsAlgClosed M]
    (h : jDen (branchQuartic A) ≠ 0) (r : M) :
    ∃ P : M × M, diagramOpen A r P ∧ atPair A P.1 P.2 = 0 := by
  obtain ⟨x,hx⟩ := (finite_bad_x h r).exists_notMem
  obtain ⟨hx,hn⟩ := not_or.mp hx
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (quarticAt (branchQuartic A) x) (n := 2) (by decide)
  let P := lowerCover A (x,y)
  have he : alongT A x P.2 = y := congrArg Prod.snd (lift_lower A (P := (x,y)) hn)
  refine ⟨P,⟨hx,hn⟩,?_⟩
  have hh := cover_equation A x P.2
  rw [he,hy,eq_sub_iff_add_eq,add_eq_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hn)

end Septic.Diagram
