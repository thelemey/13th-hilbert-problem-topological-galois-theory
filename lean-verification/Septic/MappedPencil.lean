import Septic.MappedNormals

/-! Записка 47. Смена поля в формулах двух инвариантов
с отмеченной восьмой точкой. -/
namespace Septic.Diagram
variable {M N : Type} [Field M] [Field N] {x T : Label → M}
    {U W : Form M} {z : Row M}

theorem map_member (φ : M →+* N) (U W : Form M) (y : M) :
    mapForm φ (member U W y) = member (mapForm φ U) (mapForm φ W) (φ y) := by
  funext i l
  simp [mapForm,member]

theorem map_base (φ : M →+* N) (U W : Form M) :
    φ (baseResultant U W) = baseResultant (mapForm φ U) (mapForm φ W) := by
  simp [baseResultant,normal,mapForm]

theorem map_residual (φ : M →+* N) (U W : Form M) :
    φ (residualX U W) = residualX (mapForm φ U) (mapForm φ W) := by
  simp [residualX,map_base,nextResultant,normal,mapForm,map_ofNat]

theorem map_minor (φ : M →+* N) (U W : Form M) :
    φ (residualNormal U W 0) = residualNormal (mapForm φ U) (mapForm φ W) 0 := by
  simp [residualNormal,normal,specialize,quad,transpose,map_residual,mapForm]

theorem map_familyQ (φ : M →+* N) (U W : Form M) (z : Row M) (i : Fin 3) :
    φ ∘ familyQ U W z i = familyQ (mapForm φ U) (mapForm φ W) (φ ∘ z) i := by
  rw [familyQ,quartic_map,map_member]
  rfl

theorem map_familyJ (φ : M →+* N) (U W : Form M) (z : Row M) (i : Fin 3) :
    φ (familyJ U W z i) = familyJ (mapForm φ U) (mapForm φ W) (φ ∘ z) i := by
  rw [familyJ,familyQ,j_map,map_member]
  rfl

theorem map_den_j (φ : M →+* N) (Q : Quartic M) : φ (jDen Q) = jDen (φ ∘ Q) := by
  simp [jDen,invariantI,invariantJ,map_ofNat]

theorem map_den_mu (φ : M →+* N) (Q : Quartic M) (x : M) :
    φ (muDen Q x) = muDen (φ ∘ Q) (φ x) := by
  simp [muDen,invariantI,quarticAt,map_ofNat]

theorem map_mu (φ : M →+* N) (Q : Quartic M) (x : M) :
    φ (muInvariant Q x) = muInvariant (φ ∘ Q) (φ x) := by
  simp [muInvariant,map_den_mu,quarticHessian,quarticAt,quarticD,quarticDD,map_ofNat]

theorem map_familyMu (φ : M →+* N) (U W : Form M) (z : Row M) (i : Fin 3) :
    φ (familyMu U W z i) = familyMu (mapForm φ U) (mapForm φ W) (φ ∘ z) i := by
  rw [familyMu,map_mu,map_familyQ,map_residual]
  rfl

end Septic.Diagram
