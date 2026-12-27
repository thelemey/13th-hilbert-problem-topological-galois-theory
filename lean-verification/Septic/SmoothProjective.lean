import Septic.DiagramCover

/-! Записка 47. Критерий Якоби для всех четырёх аффинных
карт произведения двух проективных прямых. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {A : Form M} {x t r : M}

def flipX (A : Form R) : Form R := ![A 2,A 1,A 0]
def flipT (A : Form R) : Form R := fun i => ![A i 2,A i 1,A i 0]

theorem flipX_branch (A : Form R) : branchQuartic (flipX A) = flipQ (branchQuartic A) := by
  funext i
  fin_cases i <;> simp [branchQuartic,flipX,flipQ,convolution,transpose] <;> ring

theorem flipT_branch (A : Form R) : branchQuartic (flipT A) = branchQuartic A := by
  funext i
  fin_cases i <;> simp [branchQuartic,flipT,convolution,transpose] <;> ring

theorem flipX_pair (A : Form M) (x t : M) (hx : x ≠ 0) :
    atPair (flipX A) x t = x^2 * atPair A x⁻¹ t := by
  rw [atPair_rows,atPair_rows A]
  simp [flipX,quad]
  field_simp
  ring

theorem flipT_pair (A : Form M) (x t : M) (ht : t ≠ 0) :
    atPair (flipT A) x t = t^2 * atPair A x t⁻¹ := by
  simp [atPair,flipT,quad,specialize,transpose]
  field_simp
  ring

structure SmoothDiagram (A : Form M) : Prop where
  finite : AffineSmooth A
  horizontal : AffineSmooth (flipX A)
  vertical : AffineSmooth (flipT A)
  corner : AffineSmooth (flipT (flipX A))

theorem smooth_diagram (h : jDen (branchQuartic A) ≠ 0) : SmoothDiagram A :=
  ⟨affine_smooth h,affine_smooth (by rwa [flipX_branch,flip_den]),
    affine_smooth (by rwa [flipT_branch]),affine_smooth (by rwa [flipT_branch,flipX_branch,flip_den])⟩

end Septic.Diagram
