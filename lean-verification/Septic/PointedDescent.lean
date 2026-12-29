import Septic.PointedPencil
import Septic.CriticalStage

/-! Записка 49, §4. Все коэффициенты отмеченной модели лежат
в том же поле, что и три метки. Ордината отмеченной точки тоже
спускается без дополнительного квадратного расширения. -/
namespace Septic.Diagram
open IntermediateField WeierstrassCurve
variable {k Ω F : Type} [Field k] [Field Ω] [Field F] [Algebra k Ω]
    {E : IntermediateField k Ω} {x t : Label → Ω} {U W : Form Ω} {z : Row Ω}

theorem shift_map (φ : F →+* Ω) (Q : Quartic F) (r : F) :
    φ ∘ shiftQ Q r = shiftQ (φ ∘ Q) (φ r) := by
  funext i
  fin_cases i <;> simp [shiftQ,quarticAt,quarticD,map_ofNat]

theorem pointed_map (φ : F →+* Ω) (Q : Quartic F) :
    (pointed Q).map φ = pointed (φ ∘ Q) := by
  simp [WeierstrassCurve.map,pointed,map_ofNat]

theorem alongT_map (φ : F →+* Ω) (A : Form F) (r s : F) :
    φ (alongT A r s) = alongT (mapForm φ A) (φ r) (φ s) := by
  simp [alongT,specialize,quad,transpose,mapForm,map_ofNat]

theorem RegularPencil.pointed_data [IsGalois E Ω] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) :
    let B := adjoin E (Set.range z)
    ∃ (Q : Fin 3 → Quartic B) (q : Fin 3 → B), ∀ i,
      algebraMap B Ω ∘ Q i = centered U W z i ∧
      algebraMap B Ω (q i) = ordinate U W z i := by
  intro B
  obtain ⟨_,_,hr,hs⟩ := h.descend hc
  let r : B := ⟨_,B.algebraMap_mem (⟨_,hr⟩ : E)⟩
  let s : B := ⟨_,B.algebraMap_mem (⟨_,hs⟩ : E)⟩
  let A : Fin 3 → Form B := fun i m n => ⟨_,h.matrix_over hc i m n⟩
  have ha (i) : mapForm (algebraMap B Ω) (A i) = member U W (z i) := rfl
  refine ⟨fun i => shiftQ (branchQuartic (A i)) r, fun i => alongT (A i) r s, fun i => ?_⟩
  rw [shift_map,quartic_map,ha,alongT_map,ha]
  exact ⟨rfl,rfl⟩

theorem RegularPencil.pointed_models [CharZero Ω] [IsGalois E Ω] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) {a b c : Ω} (hx : RootLabels a b c x) :
    let B := adjoin E (Set.range z)
    ∃ (Q : Fin 3 → Quartic B) (q : Fin 3 → B) (_ : ∀ i, (pointed (Q i)).IsElliptic), ∀ i,
      algebraMap B Ω ∘ Q i = centered U W z i ∧
      algebraMap B Ω (q i) = ordinate U W z i ∧ (q i)^2 = Q i 0 ∧ q i ≠ 0 ∧
      (pointed (Q i)).baseChange Ω = pointed (centered U W z i) ∧
      algebraMap B Ω (pointed (Q i)).j = familyJ U W z i := by
  intro B
  obtain ⟨Q,q,he⟩ := h.pointed_data hc
  let φ := algebraMap B Ω
  have hd (i) : jDen (Q i) ≠ 0 := by
    intro hz
    have hh := map_den_j φ (Q i)
    rw [hz,map_zero,show φ ∘ Q i = _ from (he i).1,centered,shift_den] at hh
    exact (h.denominators i).1 hh.symm
  letI : ∀ i, (pointed (Q i)).IsElliptic := fun i => pointed_elliptic (hd i)
  refine ⟨Q,q,this,fun i => ⟨(he i).1,(he i).2,?_,?_,?_,?_⟩⟩
  · apply φ.injective
    rw [map_pow,show φ (q i) = _ from (he i).2,(h.origin_data hx i).1,← (he i).1]
    rfl
  · intro hn
    exact (h.origin_data hx i).2 (by rw [← (he i).2,hn,map_zero])
  · rw [WeierstrassCurve.baseChange,pointed_map,(he i).1]
  · rw [pointed_j (hd i),jInvariant,map_div₀,map_mul,map_ofNat,map_pow,map_den_j]
    have hi : algebraMap B Ω (invariantI (Q i)) = invariantI (centered U W z i) := by
      rw [← (he i).1]
      simp only [invariantI,map_ofNat,map_mul,map_add,map_sub,map_pow,Function.comp_apply]
      rfl
    rw [hi,(he i).1,centered,shift_I,shift_den]
    rfl

end Septic.Diagram
