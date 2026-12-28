import Septic.LabelStage

/-! Записка 48, §3. Поле меток содержит коэффициенты матрицы.
На разметку каждой пары критических точек достаточно одного
квадратичного присоединения с сохранением полной группы. -/
namespace Septic
open IntermediateField Diagram
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {L : IntermediateField K Ω} {x t : Label → Ω} {U W A : Form Ω} {z : Row Ω}
    {p q u v : Ω}

theorem Diagram.RegularPencil.matrix_over [IsGalois E Ω] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) (i m n) :
    member U W (z i) m n ∈ (adjoin E (Set.range z)).restrictScalars k := by
  obtain ⟨hu,hw,_⟩ := h.descend hc
  let D := adjoin E (Set.range z)
  have he {v : Ω} (hv : v ∈ E) : v ∈ D := D.algebraMap_mem (⟨v,hv⟩ : E)
  exact D.add_mem (he (hu m n)) (D.mul_mem
    (subset_adjoin E _ (Set.mem_range_self i)) (he (hw m n)))

theorem diagram_chart_mem (hm : ∀ i j, A i j ∈ E) (l) : chart A l ∈ E := by
  have hn (i) : rowNormal A i ∈ E := by
    fin_cases i <;> simp [rowNormal,normal] <;> exact E.sub_mem
      (E.mul_mem (hm _ _) (hm _ _)) (E.mul_mem (hm _ _) (hm _ _))
  exact E.div_mem (hn _) (hn _)

theorem left_at_mem (hm : ∀ i j, A i j ∈ E) (hp : p ∈ E) (hu : u ∈ E) :
    quad (leftCoeffs A p) u ∈ E := by
  have hl (i) : leftCoeffs A p i ∈ E := E.add_mem
    (E.mul_mem (E.mul_mem (by norm_num) hp) (hm _ _)) (E.mul_mem (pow_mem hp 2) (hm _ _))
  exact E.add_mem (E.add_mem (hl _) (E.mul_mem (hl _) hu)) (E.mul_mem (hl _) (pow_mem hu 2))

variable [CharZero Ω] [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : PermutesSeven ρ y)
include hρ

theorem enlarge_quadratic (s : FullStage L E) {a b : Ω} (ha : a ∈ E) (hb : b ∈ E)
    (he : p^2+a*p+b = 0) :
    ∃ F : IntermediateField k Ω, E ≤ F ∧ FullStage L F ∧ p ∈ F := by
  obtain ⟨π,_⟩ := stage_action ρ y hρ s.tower.le s.inter
  exact ⟨_,fun v hv => E⟮p⟯.algebraMap_mem (⟨v,hv⟩ : E),
    s.quadratic π ⟨a,ha⟩ ⟨b,hb⟩ he,mem_adjoin_simple_self E p⟩

theorem enlarge_critical (s : FullStage L E) (hm : ∀ i j, A i j ∈ E)
    (hc : CriticalPairData (chart A) p q) :
    ∃ F : IntermediateField k Ω, E ≤ F ∧ FullStage L F ∧ p ∈ F ∧ q ∈ F := by
  have ha := diagram_chart_mem hm 0
  have hb := diagram_chart_mem hm 1
  have hp := hc.left
  have hq := hc.right
  have he : p^2+(-(2*chart A 1)/chart A 0)*p+(chart A 0)⁻¹ = 0 := by
    rw [hc.sum,hc.product]
    field_simp
    ring
  obtain ⟨F,hl,hf,hm'⟩ := enlarge_quadratic ρ y hρ s
    (E.div_mem (E.neg_mem (E.mul_mem (by norm_num) hb)) ha) (E.inv_mem ha) he
  refine ⟨F,hl,hf,hm',?_⟩
  have e : (chart A 0)⁻¹/p = q := by rw [hc.product,inv_inv];field_simp
  exact e ▸ (F.div_mem (hl (E.inv_mem ha)) hm')

theorem enlarge_both (s : FullStage L E) (hm : ∀ i j, A i j ∈ E)
    (hc : CriticalPairData (chart A) p q) (hd : CriticalPairData (chart (transpose A)) u v) :
    ∃ F : IntermediateField k Ω, E ≤ F ∧ FullStage L F ∧ p ∈ F ∧ q ∈ F ∧ u ∈ F ∧ v ∈ F := by
  obtain ⟨F,hl,hf,hp,hq⟩ := enlarge_critical ρ y hρ s hm hc
  obtain ⟨B,hb,hs,hu,hv⟩ := enlarge_critical ρ y hρ hf (fun i j => hl (hm j i)) hd
  exact ⟨B,hl.trans hb,hs,hb hp,hb hq,hu,hv⟩

end Septic
