import Septic.CubicTargets
import Septic.ArrowValues

/-! Записка 50. Лемма 2 для всех пучков с ненулевым определителем и стрелок степени не выше двух. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}

structure Outputs (t u : Label → M) {n : ℕ} (z : Fin n → Label → M) : Prop where
  inj : ∀ i, Function.Injective (z i)
  left : ∀ i, QuadMap t (z i)
  right : ∀ i, QuadMap u (z i)
  distinct : ∀ i j, ProjectivePair (z i) (z j) → i = j

variable {n : ℕ} {z : Fin n → Label → M}

theorem Outputs.present (h : Outputs t u z) :
    ∃ B : Fin n → Presentation M, (∀ i, (B i).Through t u) ∧
      (∀ i, Values (B i).l t (z i)) ∧ (∀ i, Values (B i).r u (z i)) ∧
      ∀ i j, (B i).SameTarget (B j) → i = j := by
  choose L hl using fun i => values_of_quad (h.left i)
  choose R hr using fun i => values_of_quad (h.right i)
  let B : Fin n → Presentation M := fun i => ⟨L i,R i⟩
  refine ⟨B,fun i => Values.through (hl i) (hr i) (h.inj i),hl,hr,?_⟩
  intro i j he
  exact h.distinct i j (Values.same_target (hl i) (hl j) he)

theorem Outputs.bound (h : Outputs t u z) (ht : Function.Injective t)
    (hu : Function.Injective u) (hs : NoSix t u)
    {W : Form M} (hW : W ∈ LinearMap.ker (conditions t u)) (hw : determinant W ≠ 0) :
    n ≤ 3 := by
  obtain ⟨B,hb,_,_,hd⟩ := h.present
  exact at_most_three ht hu hs hW hw B hb hd

end Septic.Descent
