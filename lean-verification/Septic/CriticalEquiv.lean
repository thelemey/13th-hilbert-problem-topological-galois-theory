import Septic.FrameDifference
import Septic.ProjectionRecovery

/-! Записка 50. Восстановление критической пары по конфигурации семи значений. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

theorem axes_projective (h : GraphEq y z B.a B.b B.c B.e) (ha : Axes B) :
    ProjectivePair (squared y) (squared z) := by
  refine ⟨B.a^2,B.b^2,B.c^2,B.e^2,?_,fun i => ?_⟩
  · have hn := B.det
    rcases ha with ⟨hb,hc⟩|⟨hb,hc⟩ <;> simpa [hb,hc] using hn
  have he := congrArg (fun x : M => x^2) (h i)
  rcases ha with ⟨hb,hc⟩|⟨hb,hc⟩ <;> simpa [squared,hb,hc,mul_pow] using he

theorem same_critical_iff [CharZero M] (hi : Function.Injective x)
    (h : GraphEq x y B.a B.b B.c B.e) (g : GraphEq x z G.a G.b G.c G.e) :
    SameCritical G B ↔ ProjectivePair (squared y) (squared z) := by
  have he := transition_graph (B := B) (G := G) h g
  refine ⟨fun hs => axes_projective he (same_axes hs),?_⟩
  rintro ⟨p,q,r,v,hf,hg⟩
  have hj : Function.Injective y :=
    (show ProjectivePair x y from ⟨_,_,_,_,B.det,h⟩).injective hi
  apply axes_same
  rcases square_axes hj (transition G B).det he hf hg with ⟨hb,hc,_,_⟩|⟨ha,he,_,_⟩
  · exact .inl ⟨hb,hc⟩
  · exact .inr ⟨ha,he⟩

def conjugateFrame (σ : M ≃ₐ[D] M) (B : Frame M) : Frame M :=
  ⟨σ B.a,σ B.b,σ B.c,σ B.e,by
    rw [← map_mul,← map_mul,← map_sub]
    exact (map_ne_zero σ).mpr B.det⟩

theorem conjugate_graph (σ : M ≃ₐ[D] M) (h : GraphEq x y B.a B.b B.c B.e) :
    let T := conjugateFrame σ B
    GraphEq (σ ∘ x) (σ ∘ y) T.a T.b T.c T.e := by
  intro T i
  simpa only [map_add,map_mul] using congrArg σ (h i)

theorem conjugate_quad (σ : M ≃ₐ[D] M) (B : Frame M) (i : Fin 3) :
    branchQuad (conjugateFrame σ B) i = σ (branchQuad B i) := by
  fin_cases i <;> simp [branchQuad,conjugateFrame]

theorem fixed_pair [CharZero k] (σ : M ≃ₐ[D] M) (hi : Function.Injective z)
    (hz : crossField k z ≤ D) : ProjectivePair z (σ ∘ z) := by
  obtain ⟨Y,_,he⟩ := finite_frame k hi
  have hh := he.map σ.toRingEquiv.toRingHom
  rw [fixed_marks σ (t := algebraMap (crossField k z) M ∘ Y)
    (fun i => hz (Y i).property)] at hh
  exact he.trans hh.symm

end Septic.Descent
