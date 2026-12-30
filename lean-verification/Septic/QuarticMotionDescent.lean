import Septic.QuarticMotionLift
import Septic.QuarticMotionClosed

/-! Записка 62. §4. Равенство условий определённости над произвольным промежуточным полем, содержащим a,b,c. -/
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

theorem normalized_iff {e : Fin 3} (he : D (parameters (septic a b z) 3 e) = 1)
    {F : IntermediateField k M} (ha : a ∈ F) (hb : b ∈ F) (hz : z ∈ F) :
    (∀ i, D (parameters (septic a b z) 3 i) ∈ F) ↔ u ∈ F ∧ v ∈ F ∧ w ∈ F := by
  let N := AlgebraicClosure M
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap M N).injective
  let j := algebraMap M N
  let F' := F.map (IsScalarTower.toAlgHom k M N)
  have hmem (y : M) : j y ∈ F' ↔ y ∈ F := by
    constructor
    · rintro ⟨t,ht,ht'⟩
      have heq : t = y := j.injective ht'
      exact heq ▸ ht
    exact fun h => ⟨y,h,rfl⟩
  obtain ⟨d,h⟩ := extend_algebraic (M:=N) D
  obtain ⟨hf',hx',hd',hy',hs',hp⟩ := lift_data hf hx hd hy hs h
  have he' : d (parameters (septic (j a) (j b) (j z)) 3 e) = 1 := by
    rw [hp,he,map_one]
  have hh := normalized_closed hf' hx' hd' hy' hs' he'
    ((hmem a).mpr ha) ((hmem b).mpr hb) ((hmem z).mpr hz)
  have hm (y : M) : algebraMap M N y ∈ F' ↔ y ∈ F := hmem y
  simpa only [hp,hm] using hh

end Septic.QuarticMotion
