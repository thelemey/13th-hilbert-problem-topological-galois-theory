import Septic.PriceCutGenChart
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.MvPolynomial.Funext

/-! Записка 58. §3. Конечная система карт и геометрическое условие на степень. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {S : Set (Vec n M)}

def Atlas (k : Type) [Field k] [Algebra k M] (R : Rep n M G) (S : Set (Vec n M)) : Prop :=
  ∃ (I : Type) (_ : Finite I) (U : I → Set (Vec n M)),
    (∀ i, Chart k R (U i)) ∧ ∀ x ∈ S, ∃ i, x ∈ U i

theorem Atlas.field (h : Atlas k R S) (hx : x ∈ S) :
    ∃ (L : IntermediateField k M) (y : Vec n M),
      Algebra.trdeg k L ≤ 1 ∧ Ray y x ∧ ∀ i, y i ∈ L := by
  obtain ⟨_,_,_,hu,hs⟩ := h
  obtain ⟨i,hi⟩ := hs _ hx
  exact (hu i).field hi

theorem Atlas.exceptions [Finite G] (h : Atlas k R S) (hc : Over R c) : Exceptions R S := by
  obtain ⟨_,_,_,hu,hs⟩ := h
  choose B hf hn hb using fun i => (hu i).exceptions hc
  refine ⟨⋃ i, B i,Set.finite_iUnion hf,?_,?_⟩
  · intro b hh
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    exact hn i b hi
  intro x hx hh he
  obtain ⟨i,hi⟩ := hs _ hx
  obtain ⟨b,hb',hr⟩ := hb i x hi hh he
  exact ⟨b,Set.mem_iUnion.mpr ⟨i,hb'⟩,hr⟩

def Cut (S : Set (Vec n M)) (a x : Vec n M) := x ∈ S ∧ x ≠ 0 ∧ dotProduct a x = 0

def Section (S : Set (Vec n M)) (a : Vec n M) (s : ℕ) : Prop :=
  (∃ x, Cut S a x) ∧ ∃ t : Fin s → Vec n M, ∀ x, Cut S a x → ∃ i, Ray (t i) x

/-- Геометрическое условие на степень. На непустом открытом множестве гиперплоскостей
сечение непусто и имеет не более s различных геометрических точек. -/
def DegreeBound (S : Set (Vec n M)) (s : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin n) M, p ≠ 0 ∧ ∀ a, MvPolynomial.eval a p ≠ 0 → Section S a s

structure Curve (k : Type) [Field k] [Algebra k M] (R : Rep n M G)
    (S : Set (Vec n M)) (s : ℕ) : Prop where
  atlas : Atlas k R S
  degree : DegreeBound S s
  stable : ∀ g, ∀ x ∈ S, R g x ∈ S
  defined : ∀ σ : M ≃ₐ[k] M, ∀ x ∈ S, σ ∘ x ∈ S

end CutGen

end Septic.Price
