import Septic.MovingControl
import Septic.IndependentJets

/-! Записка 49, предложение 3. Свидетельство полного ранга
промежуточной конфигурации, совместимое с заменой поля. -/
namespace Septic.Control
open Diagram Diagram.Sample IntermediateField
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] {d : Fin 3 → Derivation k M M} {δ : Fin 3 → Derivation k N N}
    {a b c u : M} {x T : Label → M} {v : Label → N} {A : Form M}

def Branch (d : Fin 3 → Derivation k M M) (T : Label → M) (A : Form M) : Prop :=
  ∃ (p q : M) (I : Fin 3 → Label), CriticalPairData (chart A) p q ∧ p ≠ q ∧
    (∀ i, T i-q ≠ 0) ∧ Function.Injective (criticalImage p q T) ∧
    determinant (Diagram.jacobian d (normalized (criticalImage p q T) ∘ I)) ≠ 0

def Branches (d : Fin 3 → Derivation k M M) (T : Label → M) (U W : Form M) (z : Row M) :=
  ∀ n, Branch d T (member U W (z n))

theorem branch [CharZero M] [CharZero N] [IsAlgClosed M]
    (hd : Directions d a b c T) (hi : Function.Injective T)
    (hx : RootLabels a b c x) (g : GradientLift d δ v) (hv : AlgebraicIndependent M v)
    (hy : ∀ i l, δ i (algebraMap M N (T l)) = v l * algebraMap M N (d i (x l)))
    (hn : pairing (gradientRow d u) (kernelVector d A) ≠ 0) :
    Branch δ (algebraMap M N ∘ T) (mapForm (algebraMap M N) A) := by
  let φ := algebraMap M N
  let F := adjoin k (Set.range T)
  have hm (i) : T i ∈ F := subset_adjoin _ _ (Set.mem_range_self _)
  obtain ⟨p,q,hc,hp,hq⟩ := independent_critical (frozen_independent (s := chart A) hd hn)
  obtain ⟨I,hI⟩ := moving_control hd hi hx g hv hy hn hc hm hp hq
  have he : criticalImage (φ p) (φ q) (φ ∘ T) = φ ∘ criticalImage p q T := by
    funext l
    simp [criticalImage,moving]
  refine ⟨φ p,φ q,I,?_,φ.injective.ne (sub_ne_zero.mp (moving_distinct hq)),?_,?_,hI⟩
  · refine ⟨(map_ne_zero_iff φ φ.injective).mpr hc.left,
      (map_ne_zero_iff φ φ.injective).mpr hc.right,?_,?_⟩
    · rw [← chart_map,hc.product,map_inv₀,map_mul]
    · rw [← chart_map,hc.sum,map_div₀,map_add,map_inv₀,map_inv₀,map_ofNat]
  · exact fun i => sub_ne_zero.mpr (φ.injective.ne (sub_ne_zero.mp (second_pole hq (hm i))))
  · rw [he]
    exact φ.injective.comp (critical_distinct hm hi hp hq)

end Septic.Control
