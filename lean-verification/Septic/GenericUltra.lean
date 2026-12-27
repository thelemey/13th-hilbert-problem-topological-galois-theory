import Septic.UltraDerivative
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Записка 47. Семейство, встречающее все главные открытые,
задаёт независимую точку над полем коэффициентов в ультрастепени. -/
namespace Septic
open Filter
variable {ι M : Type} [Field M] {U : Ultrafilter ι}
open scoped Ultra
open MvPolynomial
variable {σ : Type}

def ultraTuple (U : Ultrafilter ι) (x : ι → σ → M) (l : σ) : Ultra U M :=
  germMap U M (fun i => x i l)

theorem ultra_eval (U : Ultrafilter ι) (x : ι → σ → M) (p : MvPolynomial σ M) :
    aeval (ultraTuple U x) p = germMap U M (fun i => eval (x i) p) := by
  let e : MvPolynomial σ M →+* (ι → M) := Pi.ringHom (fun i => eval (x i))
  have he : (aeval (ultraTuple U x) : MvPolynomial σ M →ₐ[M] _).toRingHom =
      (germMap U M).comp e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change aeval (ultraTuple U x) (C a) = germMap U M (fun i => eval (x i) (C a))
      simp only [aeval_C,eval_C]
      rfl
    · intro n
      change aeval (ultraTuple U x) (X n) = germMap U M (fun i => eval (x i) (X n))
      simp only [aeval_X,eval_X]
      rfl
  exact DFunLike.congr_fun he p

theorem generic_ultra (x : ι → σ → M)
    (h : ∀ (J : Type) [Fintype J] (p : J → MvPolynomial σ M), (∀ j, p j ≠ 0) →
      ∃ i, ∀ j, eval (x i) (p j) ≠ 0) :
    ∃ U : Ultrafilter ι, AlgebraicIndependent M (ultraTuple U x) := by
  classical
  let s (p : {p : MvPolynomial σ M // p ≠ 0}) := {i | eval (x i) p.val ≠ 0}
  have hh (T : Finset (Set ι)) (ht : (T : Set (Set ι)) ⊆ Set.range s) :
      (⋂₀ (T : Set (Set ι))).Nonempty := by
    have hs (t : T) : ∃ p, s p = t.val := ht t.property
    choose p hp using hs
    obtain ⟨i,hi⟩ := h T (fun t => (p t).val) (fun t => (p t).property)
    refine ⟨i,Set.mem_sInter.mpr ?_⟩
    intro t hT
    rw [← show s (p ⟨t,hT⟩) = t from hp _]
    exact hi _
  obtain ⟨U,hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ hh
  refine ⟨U,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  by_contra hn
  rw [ultra_eval] at hp
  exact (germ_nonzero (U := U) (f := fun i => eval (x i) p)).mpr
    (hu (Set.mem_range_self (⟨p,hn⟩ : {p : MvPolynomial σ M // p ≠ 0}))) hp

end Septic
