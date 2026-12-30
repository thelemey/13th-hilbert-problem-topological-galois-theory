import Septic.TorusGenericCost
import Septic.TorusDirectMove
import Septic.TorusProfile

/-! Записка 57. §§1–4. Нижние границы для спуска самой алгебры уравнения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
open scoped TensorProduct
variable {D : IntermediateField k E} {d : ℕ}

open Polynomial Descent

/-- Спуск уравнения с данным списком корней. -/
def Descends {ι : Type} [Fintype ι] (E : IntermediateField k Ω) (z : ι → Ω) (d : ℕ) : Prop :=
  ∃ p : Polynomial E, p.map (algebraMap E Ω) = pointsPolynomial univ z ∧ Direct E p d

theorem Descends.route [CharZero Ω] {ι : Type} [Fintype ι] {z : ι → Ω}
    (h : Descends E z d) : ∃ F, Route E F [d] ∧ ∀ i, z i ∈ F := by
  obtain ⟨p,hp,hd⟩ := h
  obtain ⟨F,hm,hf⟩ := hd.split hp
  exact ⟨F,.cons hm (.nil _),hf⟩

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (ha : AlgebraicIndependent k x)

include ha

theorem direct_degree (he : unorderedField k x ≤ E) (hd : Descends E x d) :
    2 ^ (n/2-d) ∣ extensionDegree (unorderedField k x) E := by
  obtain ⟨F,hr,hf⟩ := hd.route
  simpa only [List.sum_singleton] using generic_cost ha he hr hf

theorem direct_odd (he : unorderedField k x ≤ E) (ho : Odd (extensionDegree (unorderedField k x) E))
    (hd : Descends E x d) : n/2 ≤ d := by
  obtain ⟨F,hr,hf⟩ := hd.route
  simpa only [List.sum_singleton] using generic_odd ha he ho hr hf

theorem oriented_direct (he : (orientation n).base k x ≤ E)
    (ho : Odd (extensionDegree ((orientation n).base k x) E)) (hd : Descends E x d) :
    2*(n/4) ≤ d := by
  obtain ⟨F,hr,hf⟩ := hd.route
  simpa only [List.sum_singleton] using oriented_odd ha he ho hr hf

omit ha in
theorem no_direct_seven {x : Fin 7 → Ω} (ha : AlgebraicIndependent k x)
    (he : unorderedField k x ≤ E) (ho : Odd (extensionDegree (unorderedField k x) E)) :
    ¬ Descends E x 2 :=
  fun hd => (by decide : ¬ (7:ℕ)/2 ≤ 2) (direct_odd ha he ho hd)

theorem direct_radicals (hy : ∀ i, y i ^ 2 = x i) (he : generated k x ≤ E)
    (hd : Descends E (wave y) d) : 2 ^ (n-d) ∣ extensionDegree (generated k x) E := by
  obtain ⟨F,hr,hf⟩ := hd.route
  have hh : generated k y ≤ F := by
    rw [← wave_generate k y]
    exact adjoin_le_iff.mpr (Set.range_subset_iff.mpr hf)
  simpa only [List.sum_singleton] using base_degree ha hy he hr (fun i => hh (inside k y i).property)

end Septic.Torus
