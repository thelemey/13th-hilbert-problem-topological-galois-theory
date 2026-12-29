import Septic.NinetyAverage
import Septic.NinetyFrameStart
import Septic.NinetyRR
import Septic.NinetyFree

/-! Записка 52. Галуа-спуск системы столбцов, вычисление степени и существование сечения. -/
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
variable (ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix ι ι k)

theorem descended_columns [Fintype (M ≃ₐ[k⟮s⟯] M)] (S : Finset ι) :
    ∃ U : Matrix ι ι M, U.det ≠ 0 ∧ ∀ j ∈ S, U.col j ∈ descended ρ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨t,ht⟩ := average_nonzero ρ ha j
    let u := average ρ t (A.col j)
    refine ⟨A.updateCol j u,ht,?_⟩
    intro i hi
    by_cases h : i = j
    · subst i
      rw [show (A.updateCol j u).col j = u from funext fun _ => updateCol_self ..]
      exact average_mem ρ _ _
    rw [show (A.updateCol j u).col i = A.col i from funext fun _ => updateCol_ne h]
    exact hA i ((mem_insert.mp hi).resolve_left h)

theorem representation_frame (h : CurveField k M) (hs : Transcendental k s) (B : Layers l s) :
    ∃ (d : ι → ℤ) (U : Matrix ι ι M), Frame B (descended ρ) d U := by
  haveI := finite_parameter h.fg h.trdeg hs
  letI : Fintype (M ≃ₐ[k⟮s⟯] M) := Fintype.ofFinite _
  obtain ⟨A,ha,hA⟩ := descended_columns ρ univ
  exact initial_frame h hs B ha (fun i => hA i (mem_univ i))

variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)
    {B : Layers l s} (hn : Fintype.card ι = 10) (ht : Profile B (descended ρ) 4 14 27)
include m₀ hn ht

theorem ten_covariant :
    ∃ (d : ι → ℤ) (A : Matrix ι ι M) (j : ι),
      Minimal B (descended ρ) d A ∧ -(∑ i, d i) = -9 ∧ d j = 0 ∧
      A.col j ≠ 0 ∧ ∀ i, A i j ∈ B.sections := by
  obtain ⟨_,_,F⟩ := representation_frame ρ m₀.properties.1 m₀.trans B
  obtain ⟨d,A,j,H,hj⟩ := F.positive_euler m₀ (uniform_action ρ) ht (by rw [hn]; decide)
  have he := H.formula m₀ (uniform_action ρ) ht
  rw [hn] at he
  obtain ⟨i,hi⟩ := H.1.nonzero j
  have hb := H.1.bounds j
  rw [hj] at hb
  exact ⟨d,A,j,H,by omega,hj,fun hh => hi (congrFun hh i),hb.section⟩

theorem ten_free (w : Place k M) :
    ∃ y ∈ B.sections, y ≠ 0 ∧ placeOrder w.val y + B.coeff w.val = 0 := by
  obtain ⟨_,_,H⟩ := representation_frame ρ m₀.properties.1 m₀.trans B
  obtain ⟨_,hs,hx⟩ := H.ten m₀ (uniform_action ρ) hn ht
  exact m₀.free B hx hs w

end Septic.Ninety
