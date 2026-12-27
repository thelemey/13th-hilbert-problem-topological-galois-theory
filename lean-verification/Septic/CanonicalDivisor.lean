import Septic.DifferentialOrder
import Mathlib.Algebra.BigOperators.Finprod

/-! Записки 45–46. Канонический дивизор дифференциала, двойственного
ненулевому дифференцированию d. Коэффициент в месте v равен
−ord_v(dπ) для любого униформизатора π. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}

open scoped Classical in
noncomputable def localParameter (v : Valuation M ℤᵐ⁰) : M :=
  if hv : Function.Surjective v then (uniformizer_order hv).choose else 0

theorem CurvePlace.parameter (hv : CurvePlace F v) : UniformizerAt v (localParameter v) := by
  rw [localParameter,dif_pos hv.1]
  exact (uniformizer_order hv.1).choose_spec

noncomputable def canonicalCoeff (d : Derivation F M M) (v : Valuation M ℤᵐ⁰) : ℤ :=
  -placeOrder v (d (localParameter v))

open scoped Classical in
noncomputable def canonicalDegree (d : Derivation F M M) : ℤ :=
  ∑ᶠ v : Valuation M ℤᵐ⁰, if CurvePlace F v then canonicalCoeff d v else 0

structure CanonicalSupport (d : Derivation F M M) (S : Finset (Valuation M ℤᵐ⁰)) : Prop where
  valid : ∀ v ∈ S, CurvePlace F v
  cover : ∀ v, CurvePlace F v → canonicalCoeff d v ≠ 0 → v ∈ S

theorem CanonicalSupport.degree (hs : CanonicalSupport d S) :
    canonicalDegree d = ∑ v ∈ S, canonicalCoeff d v := by
  classical
  unfold canonicalDegree
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact sum_congr rfl fun v hv => if_pos (hs.valid v hv)
  · intro v hv
    rw [Function.mem_support] at hv
    split at hv
    · exact hs.cover _ ‹_› hv
    · contradiction

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
include h hd

theorem CurveField.canonical_at (hv : CurvePlace F v) (hp : UniformizerAt v π) :
    canonicalCoeff d v = -placeOrder v (d π) := by
  have he := h.derivative_order hv hv.parameter hd (x := π) (by rw [hp.2];decide)
  rw [hp.2] at he
  unfold canonicalCoeff
  omega

omit h [CharZero M] in
theorem moving_transcendental : ∃ x, Transcendental F x ∧ d x ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a : M, d a ≠ 0 := by
    by_contra! hh
    exact hd (Derivation.ext hh)
  refine ⟨a,fun ht => ?_,ha⟩
  have hh : a ∈ algebraicClosure F M := mem_algebraicClosure_iff.mpr ht
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M)] at hh
  obtain ⟨b,rfl⟩ := mem_bot.mp hh
  exact ha (d.map_algebraMap b)

theorem CurveField.canonical_support : ∃ S, CanonicalSupport d S := by
  classical
  obtain ⟨x,hx,hn⟩ := moving_transcendental hd
  obtain ⟨R,⟨B,hB⟩,hr⟩ := h.affine_places hx
  obtain ⟨S,hs,hc⟩ := h.support (insert x (insert (d x) (B.image d)))
  refine ⟨S,hs,fun v hv hh => ?_⟩
  by_contra hout
  have he (a) (ha : a ∈ insert x (insert (d x) (B.image d))) : placeOrder v a = 0 :=
    not_ne_iff.mp (fun h₀ => hout (hc a ha v hv h₀))
  have hl (a) (ha : a ∈ insert x (insert (d x) (B.image d))) : v a ≤ 1 :=
    le_of_not_gt fun hu => (order_of_pole v hu).ne (he a ha)
  have ht := hl x (by simp)
  have hb (a) (ha : a ∈ B) : v (d a) ≤ 1 :=
    hl _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem d ha)))
  have ha := affine_derivative_bound hB (hr v hv ht) hb hv.parameter.small.le
  have hu := h.uniformizer_bound hv hv.parameter d ht
  rw [val_one_of_order hn (he (d x) (by simp))] at hu
  exact hh (by rw [canonicalCoeff,order_of_unit _ (le_antisymm ha hu),neg_zero])

end Septic
