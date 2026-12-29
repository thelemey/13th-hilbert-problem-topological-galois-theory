import Septic.NinetyFrame

/-! Записка 52. Существование системы с минимальной суммой скручиваний. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}

def Minimal (B : Layers l s) (V : Submodule k⟮s⟯ (ι → M))
    (d : ι → ℤ) (A : Matrix ι ι M) : Prop :=
  Frame B V d A ∧ ∀ (d' : ι → ℤ) (A' : Matrix ι ι M), Frame B V d' A' →
    ∑ i, d i ≤ ∑ i, d' i

variable [CharZero M] [IsAlgClosed k] (h : CurveField k M)
include h

theorem Frame.nonneg (F : Frame B V d A) (j : ι) : 0 ≤ d j := by
  by_contra! hh
  obtain ⟨i,hi⟩ := F.nonzero j
  obtain ⟨S,hS,hc,he⟩ := B.degree_section h (A i j)
  let f (v : Valuation M ℤᵐ⁰) := placeOrder v (A i j) + B.coeff v
  have hp (v) (hv : v ∈ B.seven) : 1 ≤ f v := by
    obtain ⟨hu,hn⟩ := (B.seven_mem v).mp hv
    let w : Place k M := ⟨v,hu⟩
    have hw : 1 < w.val s := lt_of_not_ge fun hl => hn.not_ge (order_nonneg _ hl)
    have ht : 5-7*d j ≤ placeOrder v (A i j) := (atLeast_iff hi).mp ((F.bounds j).2 w hw i)
    unfold f
    rw [show B.coeff v = -5 from B.pole_coeff hw]
    omega
  have ht : B.seven ⊆ S := by
    intro v hv
    have hu := hp v hv
    exact hc ⟨v,((B.seven_mem _).mp hv).1⟩ (show f v ≠ 0 by omega)
  have hl (v) (hv : v ∈ S) (hn : v ∉ B.seven) : 0 ≤ f v := by
    have hu : v s ≤ 1 := le_of_not_gt fun ha =>
      hn ((B.seven_mem v).mpr ⟨hS v hv,order_of_pole v ha⟩)
    have hd : -B.coeff v ≤ placeOrder v (A i j) :=
      (atLeast_iff hi).mp ((F.bounds j).1 ⟨v,hS v hv⟩ hu i)
    unfold f
    omega
  have hu : (360:ℤ) ≤ 90 := calc
    _ = ∑ _v ∈ B.seven, (1:ℤ) := by simp [B.seven_card]
    _ ≤ ∑ v ∈ B.seven, f v := sum_le_sum hp
    _ ≤ ∑ v ∈ S, f v := sum_le_sum_of_subset_of_nonneg ht hl
    _ = 90 := he
  omega

theorem Frame.minimize (F : Frame B V d A) :
    ∃ (d' : ι → ℤ) (A' : Matrix ι ι M), Minimal B V d' A' := by
  let P (n : ℤ) := ∃ (t : ι → ℤ) (U : Matrix ι ι M), Frame B V t U ∧ ∑ i, t i = n
  have hp : ∃ n : ℤ, ∀ b : ℤ, P b → n ≤ b := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,U,hU,rfl⟩
    exact sum_nonneg fun i _ => hU.nonneg h i
  obtain ⟨_,⟨t,U,hU,rfl⟩,hl⟩ := Int.exists_least_of_bdd hp ⟨_,d,A,F,rfl⟩
  exact ⟨t,U,hU,fun d' A' h' => hl _ ⟨d',A',h',rfl⟩⟩

end Septic.Ninety
