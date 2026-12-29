import Septic.MatchTriple

/-! Записка 50. Лемма 2. Произведение двух уравнений графиков как форма бистепени (2,2). -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter

def graph (f : Frame M) (x y : M) := (f.c*x+f.e)*y-(f.a*x+f.b)

def graphProduct (f g : Frame M) : Form M :=
  ![![f.b*g.b,-(f.b*g.e+f.e*g.b),f.e*g.e],
    ![f.a*g.b+f.b*g.a,-(f.a*g.e+f.e*g.a+f.c*g.b+f.b*g.c),f.c*g.e+f.e*g.c],
    ![f.a*g.a,-(f.a*g.c+f.c*g.a),f.c*g.c]]

theorem graphProduct_eval (f g : Frame M) (x y : M) :
    atPair (graphProduct f g) x y = graph f x y * graph g x y := by
  simp [atPair,quad,specialize,transpose,graphProduct,graph]
  ring

theorem graph_zero (f : Frame M) (i : Label) :
    graph f (t i) (u i) = 0 ↔ i ∈ matched f t u := by
  rw [mem_matched,graph,sub_eq_zero,Matches]

noncomputable def conditions (t u : Label → M) : Form M →ₗ[M] (Label → M) where
  toFun A i := atPair A (t i) (u i)
  map_add' A B := by
    funext i
    simp [atPair,quad,specialize,transpose]
    ring
  map_smul' c A := by
    funext i
    simp [atPair,quad,specialize,transpose]
    ring

theorem conditions_eval (A : Form M) (i : Label) :
    conditions t u A i = atPair A (t i) (u i) := rfl

end Septic.Descent
