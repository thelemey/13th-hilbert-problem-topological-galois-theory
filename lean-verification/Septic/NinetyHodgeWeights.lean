import Septic.NinetyHodgePeriod
import Septic.NinetyHodgeDimension

/-! Записка 52. §4. Подсчёт кратностей на тройках и выбор четырёх знаковых сумм. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

namespace Weights

def weight (v : Label → ℕ) (i : Fin 20) :=
  let t := basisTriples i
  v t.1 + v t.2.1 + v t.2.2

def count {n : ℕ} (e : ℕ) (v : Fin n → ℕ) (j : Fin e) :=
  (univ.filter fun i => v i % e = j.val).card

theorem multiplicity :
    count 2 weights2 = ![4,6] ∧ count 4 weights4 = ![2,3,2,3] ∧
    count 7 weights7 = ![1,2,2,1,2,1,1] := by
  refine ⟨funext ?_,funext ?_,funext ?_⟩ <;> decide +kernel

/- Последний нуль в каждом из двух списков относится к инвариантной прямой. -/
set_option maxHeartbeats 1500000 in
theorem double :
    (∀ i, count 2 (weight twoList) i = 2 * count 2 weights2 i) ∧
    (∀ i, count 4 (weight fourList) i = 2 * count 4 weights4 i) := by
  decide +kernel

abbrev line (i : Label) : ℕ := ![1,6,2,5,3,4,0] i
def signChoice (i : Fin 20) :=
  let t := basisTriples i
  t.1.val / 2 = 0 ∧ t.2.1.val / 2 = 1 ∧ t.2.2.val / 2 = 2
instance (i : Fin 20) : Decidable (signChoice i) := by unfold signChoice; infer_instance

def negative (i : Fin 20) : Prop :=
  let t := basisTriples i
  (t.1.val + t.2.1.val + t.2.2.val) % 2 = 1
instance (i : Fin 20) : Decidable (negative i) := by unfold negative; infer_instance

def selected (j : Fin 7) :=
  (univ.filter fun i => signChoice i ∧ negative i ∧ weight line i % 7 = j.val).card

def paired (j : Fin 7) :=
  (univ.filter fun i => ¬signChoice i ∧ weight line i % 7 = j.val).card

set_option maxHeartbeats 2500000 in
theorem seven :
    (univ.filter signChoice).card = 8 ∧
    (∀ j, selected j = if j.val ∈ ([0,1,2,4] : List ℕ) then 1 else 0) ∧
    (∀ j, paired j = if j.val = 0 then 0 else 2) ∧
    (∀ j, selected j + paired j / 2 = count 7 weights7 j) := by
  decide +kernel

theorem odd_centralizes :
    sign (swap (4 : Label) 5) = -1 ∧ Commute (swap (4 : Label) 5) fourCycle ∧
      Commute (swap (4 : Label) 5) (fourCycle^2) := by
  have hc : Commute (swap (4 : Label) 5) fourCycle := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  exact ⟨sign_swap (by decide),hc,hc.pow_right 2⟩

end Weights

end Hodge

end Septic.Ninety
