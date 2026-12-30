import Septic.PriceUltraBound
import Septic.CostCoefficients

/-! Записка 58. §4. Перенос степенных сумм, полиномиальной замены и обратной суммы. -/
namespace Septic.Price
open Cost Torus Torus.Ultra Filter
open scoped Classical
variable {I J M : Type} [Field M] {U : Ultrafilter I}
    {m n r : ℕ} {x : I → Fin n → M} {t : I → Fin (m+1) → M}

theorem germ_sum {A : Type} [Fintype A] (U : Ultrafilter I) (f : I → A → M) :
    germHom U (fun i => ∑ j, f i j) = ∑ j, germHom U (fun i => f i j) := by
  rw [← map_sum]
  exact congrArg (germHom U) (funext fun i => (Finset.sum_apply i Finset.univ (fun j i => f i j)).symm)

theorem family_cut (U : Ultrafilter I) (t : I → Fin (m+1) → M) (x : I → Fin n → M) :
    family U (fun i => cut (t i) ∘ x i) = cut (family U t) ∘ family U x := by
  funext j
  simp only [Function.comp_apply,family,cut,germ_sum]
  rfl

theorem family_sum (U : Ultrafilter I) (x : I → Fin n → M) :
    germHom U (fun i => invSum (x i)) = invSum (family U x) := by
  simp only [invSum,family,germ_sum]
  rfl

theorem family_moments :
    Moments m (family U x) ↔ ∀ᶠ i in (U : Filter I), Moments m (x i) := by
  unfold Moments
  rw [eventually_all]
  apply forall_congr'
  intro j
  have he : germHom U (fun i => ∑ s, x i s ^ (j.val+1)) =
      ∑ s, family U x s ^ (j.val+1) := by rw [germ_sum];rfl
  rw [← he,germ_zero]

theorem family_sol : Sol (family U x) (family U t) ↔
    ∀ᶠ i in (U : Filter I), Sol (x i) (t i) := by
  unfold Sol
  rw [← family_cut,family_moments,eventually_and]
  exact and_congr (show family U t 0 = 1 ↔ ∀ᶠ i in (U : Filter I), t i 0 = 1 from Germ.coe_eq) Iff.rfl

theorem family_injective (hi : Function.Injective (family U x)) :
    ∀ᶠ i in (U : Filter I), Function.Injective (x i) := by
  unfold Function.Injective
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  have hn : ¬ ∀ᶠ i in (U : Filter I), x i a = x i b :=
    fun hh => h (hi (Germ.coe_eq.mpr hh))
  exact ((U.em (fun i => x i a = x i b)).resolve_left hn).mono
    (fun _ hw he => (hw he).elim)

end Septic.Price
