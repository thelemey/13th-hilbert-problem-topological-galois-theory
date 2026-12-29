import Septic.FrobeniusDifferential
import Septic.FrobeniusRows

/-! Записка 54. §5. Система (3) в модуле Кэлера поля кривой. Условие Картье выражено точностью. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable {z : Label → R} {s : R} {τ : A7 →* (R ≃ₐ[k] R)}
    (hi : Function.Injective z) (he : ∀ g i, τ g (z i) = z (g • i))
    (hp : sevenPolynomial z = poly 14 s) (h : CurveField k R)
    (hn : ∀ i (a : R), a^17 ≠ z i)

structure System (τ : A7 →* (R ≃ₐ[k] R)) (W : Label → Label → Ω[R⁄k]) : Prop where
  diag : ∀ i, W i i = 0
  skew : ∀ i j, W j i = -W i j
  rows : ∀ i, ∑ j ∈ univ.erase i, W i j = 0
  equiv : ∀ g i j, Monodromy.action (τ g) (W i j) = W (g • i) (g • j)
  regular : ∀ i j, Holomorphic (W i j)
  exactForm : ∀ i j, Exact (W i j)

noncomputable def matrix (k : Type) [Field k] [Algebra k R] (z : Label → R) :
    Label → Label → Ω[R⁄k] := fun i j => pairForm k (z i) (z j)

omit [IsAlgClosed k] [CharP R 17] in
theorem diag (k : Type) [Field k] [Algebra k R] (z : Label → R) (i : Label) :
    matrix k z i i = 0 := by
  apply test_equal
  intro d
  rw [matrix,evaluate,form_diag,map_zero]

include hi he hp h

theorem form_system : System τ (matrix k z) := by
  refine ⟨diag k z,?_,?_,?_,?_,?_⟩
  · intro i j
    apply test_equal
    intro d
    rw [matrix,matrix,map_neg,evaluate,evaluate,form_neg]
  · intro i
    apply test_equal
    intro d
    simp only [map_sum,matrix,evaluate,row_erase d hi he hp,map_zero]
  · intro g i j
    simp only [matrix,equivariant,he]
  · intro i j d
    by_cases hij : i = j
    · rw [hij,diag,map_zero]
      exact fun _ _ => by rw [map_zero];exact zero_le'
    rw [matrix,evaluate]
    exact form_regular hi he hij hp h d
  · intro i j
    by_cases hij : i = j
    · exact ⟨0,by rw [hij,diag,map_zero]⟩
    refine ⟨primitive (coord (z i+z j) (z i*z j)) (ordinate (z i) (z j)),?_⟩
    apply test_equal
    intro d
    rw [Derivation.liftKaehlerDifferential_comp_D,matrix,evaluate,form_exact hi he hij hp d]

include hn in
theorem off_diagonal {i j : Label} (hij : i ≠ j) : matrix k z i j ≠ 0 := by
  have hh : z i ∉ pBase k R := by
    intro h
    obtain ⟨b,_,hb⟩ := mem_powers.mp h
    exact hn i b hb
  obtain ⟨d,hd⟩ := normalized_derivation h hh
  have hd' : d ≠ 0 := fun h => one_ne_zero (hd.symm.trans (by rw [h];rfl))
  intro hz
  have hv := congrArg d.liftKaehlerDifferential hz
  rw [matrix,evaluate,map_zero] at hv
  exact form_ne hi he hij hp h hd' hn hv

theorem system_exists :
    ∃ W, System τ W ∧ ∀ i j, i ≠ j → W i j ≠ 0 := by
  obtain ⟨_,u,_,_,_,hu,hg,hp',hn'⟩ := peel hi he hp h
  exact ⟨matrix k u,form_system hu hg hp' h,fun _ _ => off_diagonal hu hg hp' h hn'⟩

end Septic.Frobenius
