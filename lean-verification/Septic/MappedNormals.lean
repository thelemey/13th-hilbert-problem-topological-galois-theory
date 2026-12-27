import Septic.NormalRows

/-! Записка 47. Перенос инвариантов и нормалей при замене поля. -/
namespace Septic.Diagram
variable {M N : Type} [Field M] [Field N]

theorem normal_map (φ : M →+* N) (v w : Row M) :
    φ ∘ normal v w = normal (φ ∘ v) (φ ∘ w) := by
  funext i
  fin_cases i <;> simp [normal]

theorem pairing_map (φ : M →+* N) (v w : Row M) :
    φ (pairing v w) = pairing (φ ∘ v) (φ ∘ w) := by
  simp [pairing]

theorem chart_map (φ : M →+* N) (A : Form M) (i : Fin 2) :
    φ (chart A i) = chart (mapForm φ A) i := by
  have he : φ ∘ rowNormal A = rowNormal (mapForm φ A) := normal_map φ _ _
  rw [chart,map_div₀,chart,← he]
  rfl

theorem quartic_map (φ : M →+* N) (A : Form M) :
    φ ∘ branchQuartic A = branchQuartic (mapForm φ A) := by
  funext i
  fin_cases i <;> simp [branchQuartic,convolution,transpose,mapForm,map_ofNat]

theorem j_map (φ : M →+* N) (A : Form M) :
    φ (jInvariant (branchQuartic A)) = jInvariant (branchQuartic (mapForm φ A)) := by
  rw [← quartic_map]
  simp [jInvariant,jDen,invariantI,invariantJ,map_ofNat]

variable {k : Type} [Field k] [Algebra k M] [Algebra k N]
    {φ : M →+* N} {d : Fin 3 → Derivation k M M} {δ : Fin 3 → Derivation k N N}

theorem gradient_map (he : ∀ l y, φ (d l y) = δ l (φ y)) (u : M) :
    φ ∘ gradientRow d u = gradientRow δ (φ u) := funext (fun l => he l u)

theorem kernel_map (he : ∀ l y, φ (d l y) = δ l (φ y)) (A : Form M) :
    φ ∘ kernelVector d A = kernelVector δ (mapForm φ A) := by
  rw [kernelVector,normal_map,gradient_map he,gradient_map he,chart_map,chart_map]
  rfl

end Septic.Diagram
