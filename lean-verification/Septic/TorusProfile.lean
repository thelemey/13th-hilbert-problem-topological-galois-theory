import Septic.TorusPrepay
import Septic.TorusBaseCost
import Mathlib.Data.Nat.Log

/-! Записка 57. §3. Точный профиль при ограничении степени, в том числе для любого списка дальнейших присоединений. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [IsAlgClosed k] [CharZero k] [CharZero Ω] {u : List ℕ}
variable {E F : IntermediateField k Ω}

open Descent

include hi hy

theorem after_degree_iff (d : ℕ) (u : List ℕ) :
    AfterDegree (generated k x) (generated k y) d u ↔ 2 ^ (n-u.sum) ≤ d := by
  constructor
  · rintro ⟨E,he,hp,hd,F,hr,hl⟩
    exact (Nat.le_of_dvd hp (base_degree hi hy he hr (fun i => hl (inside k y i).property))).trans hd
  intro h
  obtain ⟨E,he,hp,hd,hs⟩ := auxiliary_upper hi hy u
  exact ⟨E,he,hp,hd.trans h,hs⟩

theorem least_degree (u : List ℕ) :
    IsLeast {d | AfterDegree (generated k x) (generated k y) d u} (2 ^ (n-u.sum)) :=
  ⟨(after_degree_iff hi hy _ u).mpr le_rfl,fun _ h => (after_degree_iff hi hy _ u).mp h⟩

theorem profile {d : ℕ} (hd : 0 < d) :
    IsLeast {r | AfterDegree (generated k x) (generated k y) d [r]} (n-Nat.log 2 d) := by
  have he (r : ℕ) : AfterDegree (generated k x) (generated k y) d [r] ↔ n-Nat.log 2 d ≤ r := by
    rw [after_degree_iff hi hy,← Nat.le_log_iff_pow_le Nat.one_lt_two hd.ne',
      List.sum_singleton]
    omega
  exact ⟨(he _).mpr le_rfl,fun _ h => (he _).mp h⟩

theorem odd_base (he : generated k x ≤ E) (ho : Odd (extensionDegree (generated k x) E))
    (hr : Route E F u) (hf : ∀ i, y i ∈ F) : n ≤ u.sum := by
  by_contra! h
  have hh := (dvd_pow_self 2 (show n-u.sum ≠ 0 by omega)).trans (base_degree hi hy he hr hf)
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hh)

end Septic.Torus
