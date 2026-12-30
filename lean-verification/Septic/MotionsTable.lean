import Septic.MotionsHamilton
import Septic.MotionsSharp

/-! Записка 61. §§2,6. Таблица минимальных рангов септики и исключение степеней до трёх. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {a b c : M}
    {x : Label → M} {P : M[X]} {i j : Label}

def table : Fin 6 → ℕ := ![3,3,3,2,1,0]

theorem table_entry (d : Fin 6) : table d = min 3 (7-1-(d.val+1)) := by
  fin_cases d <;> rfl

variable [CharZero M] (hi : AlgebraicIndependent k ![a,b,c]) (ht : Algebra.trdeg k M = 3)
    (hx : RootLabels a b c x)
include hi ht hx

theorem hamilton_lower (d : Fin 6) (hd : P.natDegree = d.val+1)
    (hj : values x P j ≠ values x P i) :
    table d ≤ affRank k (values x P) i j ∧ affRank k (values x P) i j ≤ rank k (values x P) ∧
    rank k (values x P) ≤ 3 := by
  have hh := (hamilton hi ht).theorem_one hx.inj (hamilton_roots hx) (by omega) hj
  rw [table_entry,← hd]
  exact hh

theorem hamilton_sharp (d : Fin 6) :
    ∃ P : M[X], P.natDegree = d.val+1 ∧ rank k (values x P) = table d ∧
      (∃ i j, values x P i = 0 ∧ values x P j = 1) ∧
      ∀ i j, values x P j ≠ values x P i → affRank k (values x P) i j = table d := by
  rw [table_entry]
  exact (hamilton hi ht).sharp hx.inj (hamilton_roots hx) (by omega) (by omega)

theorem low_degree (hp : 0 < P.natDegree) (hd : P.natDegree ≤ 3)
    (hj : values x P j ≠ values x P i) :
    affRank k (values x P) i j = 3 ∧ rank k (values x P) = 3 := by
  obtain ⟨hl,hm,hu⟩ := (hamilton hi ht).theorem_one hx.inj (hamilton_roots hx) hp hj
  omega

end Septic.Motions
