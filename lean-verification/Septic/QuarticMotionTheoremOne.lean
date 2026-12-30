import Septic.QuarticMotionChart
import Septic.QuarticMotionExtension

/-! Записка 62. §4. Теорема 1. Поле проективного направления совпадает с полем подстановки. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable [CharZero M] [IsAlgClosed k]
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs

open IntermediateField

/-- Координаты скорости перечислены по возрастанию степени, то есть Dc, Db, Da. -/
noncomputable def directionField (K : IntermediateField k M) (D : Derivation k M M)
    (a b z : M) (e : Fin 3) : IntermediateField k M :=
  K ⊔ adjoin k (Set.range fun i => D (parameters (septic a b z) 3 i) /
    D (parameters (septic a b z) 3 e))

omit hd in
theorem theorem_one {K : IntermediateField k M} (ha : a ∈ K) (hb : b ∈ K) (hz : z ∈ K)
    {e : Fin 3} (he : D (parameters (septic a b z) 3 e) ≠ 0) :
    directionField K D a b z e = K ⊔ adjoin k {u,v,w} := by
  let R := fun i => D (parameters (septic a b z) 3 i) / D (parameters (septic a b z) 3 e)
  have heq (F : IntermediateField k M) (h : K ≤ F) :
      adjoin k (Set.range R) ≤ F ↔ adjoin k {u,v,w} ≤ F := by
    rw [adjoin_le_iff,adjoin_le_iff,Set.range_subset_iff,Set.insert_subset_iff,
      Set.insert_subset_iff,Set.singleton_subset_iff]
    exact chart_iff hf hx hy hs he (h ha) (h hb) (h hz)
  change K ⊔ adjoin k (Set.range R) = K ⊔ adjoin k {u,v,w}
  exact le_antisymm (sup_le le_sup_left ((heq _ le_sup_left).mpr le_sup_right))
    (sup_le le_sup_left ((heq _ le_sup_left).mp le_sup_right))

end Septic.QuarticMotion
