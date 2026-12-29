import Septic.TraceFieldChain
import Septic.CubicExample
import Septic.SepticGroup
import Septic.HamiltonPoints

/-! Записка 50. Теорема 1 для общей септики. Вывод формул (1), (2) и случая нормального замыкания при фиксированной матрице. -/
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

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M]
    {L : IntermediateField K M} {T : IntermediateField E M}

def DescentAt (L : IntermediateField K M) (T : IntermediateField E M) [IsGalois E T]
    (X : Label → T) : Prop :=
  ∀ (i : Label) (σ : Label ↪ (E⟮X i⟯ →ₐ[E] T)), slots σ (rootAt E (X i)) = X →
    ∀ (z h : E⟮X i⟯), z ≠ 0 → Function.Injective (slots σ z) →
    crossRank k (slots σ z) = 3 → h ∈ elementU k E z → h ≠ 0 →
    7*(h^2/z)-algebraMap E E⟮X i⟯ (Algebra.trace E E⟮X i⟯ (h^2/z)) = 0 →
    ∀ (H : Frame E) (δ : E) (Y : Label → T), H.On X Y → δ ≠ 1 →
    (∀ j, (1-algebraMap E T δ*squared Y j)*slots σ z j = 1-squared Y j) →
    let B := ambientFrame H
    let D := crossField k (T.val ∘ slots σ h)
    let F₁ := coordinates K (branchQuad B)
    let F₀ := enlarge (coordinates K (entries B)) δ.val
    Algebra.trdeg k D = 1 ∧ Ruled D (crossField k (T.val ∘ slots σ z)) ∧
      FieldDescent L E D F₁ F₀

set_option maxHeartbeats 850000 in
theorem septic_descent (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) (E : IntermediateField k M) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    K ≤ E → E ⊓ L.restrictScalars k = K →
    ∃ hg : IsGalois E (stageField L E),
      letI := hg
      DescentAt L (stageField L E) (stageValue L E ∘ labelIn K x) := by
  intro K L hk hm
  let U := labelIn K x
  letI : Algebra.IsAlgebraic K M := oriented_algebraic hi ht x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  letI := stage_galois L hk
  obtain ⟨π,hπ⟩ := stage_action ρ U hρ hk hm
  have he : Algebra.trdeg k E = 3 := le_antisymm
    ((trdeg_le_of_injective E.val E.val.injective).trans ht.le)
    ((oriented_trdeg hi ht x).ge.trans (trdeg_le_of_injective (inclusion hk) (inclusion hk).injective))
  refine ⟨inferInstance,?_⟩
  intro i σ hs z h hz hj hr hh hn hI H δ Y ho hd hy
  exact trace_descent ρ U hρ π (X := stageValue L E ∘ U) hπ (fun _ => rfl) hx
    (septic_crossRank hi hx ht) (coeff_le_oriented k a b c x) hk hm he
    σ hs hz hj hr hh hn hI ho hd hy

end Septic.Descent
