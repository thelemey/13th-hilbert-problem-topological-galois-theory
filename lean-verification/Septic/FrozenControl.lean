import Septic.ControlDirections
import Septic.SampleDirections
import Septic.FreeCriticalRank
import Septic.IndependentCritical
import Septic.JacobianIndependence

/-! Записка 49, предложение 3. При замороженных метках две
координаты карты независимы над полем меток. Это даёт две
независимые строки дифференциалов нормированной конфигурации. -/
namespace Septic.Control
open Diagram Diagram.Sample IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {d : Fin 3 → Derivation k M M} {a b c u p q : M} {T : Label → M} {s : Fin 2 → M}

theorem frozen_independent (hd : Directions d a b c T)
    (hn : pairing (gradientRow d u) (normal (gradientRow d (s 0)) (gradientRow d (s 1))) ≠ 0) :
    AlgebraicIndependent (adjoin k (Set.range T)) s := by
  let F := adjoin k (Set.range T)
  have he (i) : ∀ a ∈ F, d i a = 0 := by
    apply zero_on_generated
    rintro _ ⟨l,rfl⟩
    exact hd.stationary i l
  let δ := fun i => overConstants (d i) F (he i)
  have hi := independent_of_jacobian (d := δ) (y := ![u,s 0,s 1]) hn
  have hh : ![u,s 0,s 1] ∘ (Fin.succ : Fin 2 → Fin 3) = s := by
    funext j
    fin_cases j <;> rfl
  rw [← hh]
  exact hi.comp Fin.succ (Fin.succ_injective _)

theorem frozen_rows (hd : Directions d a b c T) (hi : Function.Injective T)
    (hn : pairing (gradientRow d u) (normal (gradientRow d (s 0)) (gradientRow d (s 1))) ≠ 0)
    (hc : CriticalPairData s p q) {F : IntermediateField k M}
    (hm : ∀ i, T i ∈ F) (hp : Transcendental F p) (hq : Transcendental F⟮p⟯ q) :
    let y := normalized (criticalImage p q T)
    ∃ i j, normal (gradientRow d (y i)) (gradientRow d (y j)) ≠ 0 := by
  intro y
  apply two_rows (y := fun i => gradientRow d (y i)) hn
  intro w hw
  let D := direction d w
  have hv := velocity_of_normalized D (critical_distinct hm hi hp hq)
    (fun i => (direction_apply _ _ _).trans (hw i))
  have hz (i) : D (T i) = 0 := by
    simp [D,direction_apply,pairing,gradientRow,hd.stationary]
  obtain ⟨hl,hr⟩ := fixed_points_velocity hi hm hp hq D hz hv
  rw [← direction_apply,← direction_apply,hc.product,hc.sum]
  change D _ = 0 ∧ D _ = 0
  have h2 : D 2 = 0 := by rw [show (2:M) = 1+1 by norm_num,map_add,D.map_one_eq_zero,add_zero]
  simp [D.leibniz_inv,D.leibniz_div,D.leibniz,hl,hr,h2]

end Septic.Control
