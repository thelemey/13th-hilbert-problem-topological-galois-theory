import Septic.SpeedElimination
import Septic.StationaryRoots
import Septic.FrozenControl

/-! Записка 49, предложение 3. При семи свободных скоростях
любая ветвь с ненулевой нормалью даёт ранг три. -/
namespace Septic.Control
open Diagram Diagram.Sample IntermediateField
open scoped IntermediateField
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] [CharZero M] [CharZero N]
    {d : Fin 3 → Derivation k M M} {δ : Fin 3 → Derivation k N N}
    {a b c u p q : M} {x T : Label → M} {v : Label → N} {s : Fin 2 → M}

theorem moving_control (hd : Directions d a b c T) (hi : Function.Injective T)
    (hx : RootLabels a b c x) (g : GradientLift d δ v) (hv : AlgebraicIndependent M v)
    (hy : ∀ i l, δ i (algebraMap M N (T l)) = v l * algebraMap M N (d i (x l)))
    (hn : pairing (gradientRow d u) (normal (gradientRow d (s 0)) (gradientRow d (s 1))) ≠ 0)
    (hc : CriticalPairData s p q) {F : IntermediateField k M}
    (hm : ∀ i, T i ∈ F) (hp : Transcendental F p) (hq : Transcendental F⟮p⟯ q) :
    let φ := algebraMap M N
    let y := normalized (criticalImage (φ p) (φ q) (φ ∘ T))
    ∃ I : Fin 3 → Label, determinant (Diagram.jacobian δ (y ∘ I)) ≠ 0 := by
  intro φ y
  let t := normalized (criticalImage p q T)
  let A (i) := gradientRow d (t i)
  let B (i) := gradientRow δ (y i)
  have he : criticalImage (φ p) (φ q) (φ ∘ T) = φ ∘ criticalImage p q T := by
    funext l
    simp [criticalImage,moving]
  have ht (l) : y l = φ (t l) := by
    simp only [y,t,he,normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]
  have hf (l) : RowLift v (B l) (A l) := by
    unfold B
    rw [ht]
    exact g _
  obtain ⟨i,j,hij⟩ := frozen_rows hd hi hn hc hm hp hq
  let w := normal (B i) (B j)
  let D := direction δ w
  have hw : RowLift v w (normal (A i) (A j)) := (hf i).normal (hf j)
  let m (l) := pairing w (φ ∘ gradientRow d (x l))
  let r (l) := pairing (normal (A i) (A j)) (gradientRow d (x l))
  have hr (l) : AtRest v (m l) (r l) := hw.pair (fun _ => AtRest.scalar v _)
  have hm' (l) : D (φ (T l)) = v l*m l := by
    simp only [D,direction_apply,m,pairing,gradientRow,Function.comp_apply,φ,hy]
    ring
  by_contra hf'
  have hz : ∀ l, pairing w (B l) = 0 := rank_or_kernel (y := B) w i j rfl hf'
  have hall := φ.injective.comp (critical_distinct hm hi hp hq)
  rw [← he] at hall
  have ha := velocity_of_normalized D hall (fun l => (direction_apply _ _ _).trans (hz l))
  apply hij
  exact stationary_roots hd hx.inj hx.roots (three_stationary hv hr hi
    (fun l => distinct_from_pole hp (hm l)) (fun l => second_pole hq (hm l))
    (moving_distinct hq) D hm' ha)

end Septic.Control
