import Septic.CriticalFieldEq
import Septic.RightChoice
import Septic.TargetDegree
import Septic.JointCross
import Septic.RuledTarget

/-! Записка 50. Кубическая граница для критической пары над LD. -/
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
open Module

variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem critical_base_change (hk : K ≤ E) (hx : ∀ i, x i ∈ E) (hi : Function.Injective x)
    (hj : Function.Injective (squared y)) (h : GraphEq x y B.a B.b B.c B.e) :
    adjoin E (coordinates K (branchQuad B) : Set M) = crossField E (squared y) := by
  apply restrictScalars_injective k
  unfold crossField
  rw [restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup,adjoin_self]
  exact critical_field_eq hk hx hi hj h

theorem critical_cubic [Algebra.IsAlgebraic E M] (hk : K ≤ E) (hx : ∀ i, x i ∈ E)
    (hd : crossField k t ≤ E) (hi : Function.Injective x) (h₃ : crossRank k x = 3)
    (hj : Function.Injective (squared y)) (he : GraphEq x y B.a B.b B.c B.e)
    (hr : RightChoice k (squared y) t d r) (ha : JointAction k x t) :
    let F := adjoin E (coordinates K (branchQuad B) : Set M)
    FiniteDimensional E F ∧ finrank E F ≤ 3 := by
  rw [critical_base_change (B := B) hk hx hi hj he]
  have ht := hr.inj hj
  obtain ⟨T,_,hf⟩ := finite_frame k ht
  let U := algebraMap (crossField k t) M ∘ T
  have hn : crossRank k x ≠ crossRank k t := by rw [h₃,hr.rank];norm_num
  have hs : NoSix x U := fun f => (ha.no_four hi ht hn hf f).trans (by decide)
  have hl : QuadMap x (squared y) :=
    (QuadMap.square y).pre ⟨_,_,_,_,B.det,he⟩
  have hu : QuadMap U (squared y) := hr.arrow.pre hf.symm
  exact target_degree hs hi (hf.injective ht) hj hl hu
    (fun i => ⟨⟨_,hx i⟩,rfl⟩) (fun i => ⟨⟨_,hd (T i).property⟩,rfl⟩)

theorem critical_contains (hk : K ≤ E) (hx : ∀ i, x i ∈ E)
    (hi : Function.Injective x) (hj : Function.Injective (squared y))
    (he : GraphEq x y B.a B.b B.c B.e) (h₃ : 3 ≤ crossRank k (squared y))
    (hr : RightChoice k (squared y) t d r) :
    crossField k t ≤ E ⊔ coordinates K (branchQuad B) := by
  have hl := descend_over (hr.inj hj) hj hr.arrow hr.rank h₃ hr.free
  rw [critical_field_eq (B := B) hk hx hi hj he]
  exact hl.trans le_sup_right

end Septic.Descent
