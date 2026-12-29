import Septic.MonodromyClosed
import Septic.MonodromyClosure

/-! Записка 53. §3. Разложение по дифференциалам параметров и вычисление вертикальных производных коэффициентов. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}

def Vertical (N : IntermediateField k X) (p : Derivation k X X) : Prop :=
  ∀ a ∈ N, p a = 0

def Horizontal (N : IntermediateField k X) (ω : Ω[X⁄k]) : Prop :=
  ∀ p : Derivation k X X, Vertical N p → ev p ω = 0

variable [CharZero X] {p : Fin n → Derivation k X X}
    (hx : ∀ i, x i ∈ N)
    (ht : ∀ a ∈ N, IsAlgebraic (adjoin k (Set.range x)) a)
    (hp : ∀ i j, p j (x i) = if i = j then 1 else 0)

include ht

theorem vertical_of_basis (q : Derivation k X X) (hq : ∀ i, q (x i) = 0) : Vertical N q := by
  intro z hz
  have he := zero_on_generated q (s:=Set.range x) (by rintro _ ⟨i,rfl⟩; exact hq i)
  exact zero_on_algebraic (overConstants q _ he) (ht z hz)

include hp

theorem horizontal_expansion (h : Horizontal N ω) :
    ω = ∑ i, ev (p i) ω • D k X (x i) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff X]
  intro f
  let L : Ω[X⁄k] →ₗ[X] X := f - ∑ i, f (D k X (x i)) • ev (p i)
  let q := L.compDer (D k X)
  have hq : Vertical N q := by
    apply vertical_of_basis ht
    intro i
    change L (D k X (x i)) = 0
    simp [L,LinearMap.sum_apply,ev,hp]
  have he : ev q = L := Derivation.liftKaehlerDifferential_unique _ _
    q.liftKaehlerDifferential_comp
  have hh := h q hq
  rw [he] at hh
  simp only [L,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [map_sub,map_sum]
  simp only [map_smul,smul_eq_mul]
  simpa only [mul_comm] using hh

include hx

theorem horizontal_coefficients (hr : algebraicClosure N X = ⊥)
    (h : Horizontal N ω) (hc : Closed ω) (j : Fin n) : ev (p j) ω ∈ N := by
  have ha : IsAlgebraic N (ev (p j) ω) := by
    apply algebraic_of_all_derivations
    intro δ
    let q := δ.restrictScalars k
    have hq : Vertical N q := fun a ha => δ.map_algebraMap (⟨a,ha⟩ : N)
    have hv : Vertical N ⁅q,p j⁆ := by
      apply vertical_of_basis ht
      intro i
      rw [Derivation.commutator_apply,hq _ (hx i),hp,map_zero]
      split <;> simp
    have he := hc q (p j)
    rw [h _ hv,h q hq,map_zero,sub_zero] at he
    exact he.symm
  have hh := mem_algebraicClosure_iff.mpr ha
  rw [hr] at hh
  obtain ⟨a,he⟩ := mem_bot.mp hh
  rw [← he]
  exact a.property

end Septic.Monodromy
