import Septic.TorusDirectUpper

/-! Записка 57. §3. Профиль общего торсора (ℤ/2)ⁿ и алгебры Pₙ при ограничении степени. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [IsAlgClosed k] [CharZero k] [CharZero Ω] {u : List ℕ}

open Descent

def WithinDegree (K : IntermediateField k Ω) (b : ℕ) (H : IntermediateField k Ω → Prop) : Prop :=
  ∃ E, K ≤ E ∧ 0 < extensionDegree K E ∧ extensionDegree K E ≤ b ∧ H E

include hi hy

theorem profile_iff (b d : ℕ) :
    (WithinDegree (generated k x) b (fun E => SignModel E y d) ↔ 2 ^ (n-d) ≤ b) ∧
    (WithinDegree (generated k x) b (fun E => Descends E (wave y) d) ↔ 2 ^ (n-d) ≤ b) := by
  let K := generated k x
  have hf : WithinDegree K b (fun E => SignModel E y d) →
      WithinDegree K b (fun E => Descends E (wave y) d) := by
    rintro ⟨E,he,hp,hu,h⟩
    exact ⟨E,he,hp,hu,h.forget⟩
  have hl : WithinDegree K b (fun E => Descends E (wave y) d) → 2 ^ (n-d) ≤ b := by
    rintro ⟨E,he,hp,hu,h⟩
    exact (Nat.le_of_dvd hp (direct_radicals hi hy he h)).trans hu
  have hu : 2 ^ (n-d) ≤ b → WithinDegree K b (fun E => SignModel E y d) := by
    intro h
    obtain ⟨E,he,hp,hu,hs⟩ := sign_upper hi hy d
    exact ⟨E,he,hp,hu.trans h,hs⟩
  exact ⟨⟨hl ∘ hf,hu⟩,⟨hl,hf ∘ hu⟩⟩

theorem exact_degree (d : ℕ) :
    IsLeast {r | ∃ E, generated k x ≤ E ∧ 0 < r ∧ extensionDegree (generated k x) E = r ∧
      SignModel E y d} (2 ^ (n-d)) := by
  obtain ⟨E,he,hp,hu,hs⟩ := sign_upper hi hy d
  have hl := Nat.le_of_dvd hp (direct_radicals hi hy he hs.forget)
  refine ⟨⟨E,he,by positivity,hu.antisymm hl,hs⟩,?_⟩
  rintro _ ⟨F,hf,hp,rfl,ht⟩
  exact Nat.le_of_dvd hp (direct_radicals hi hy hf ht.forget)

theorem exact_profile {b : ℕ} (hb : 0 < b) :
    IsLeast {d | WithinDegree (generated k x) b (fun E => SignModel E y d)} (n-Nat.log 2 b) ∧
    IsLeast {d | WithinDegree (generated k x) b (fun E => Descends E (wave y) d)} (n-Nat.log 2 b) := by
  have he (d : ℕ) : 2 ^ (n-d) ≤ b ↔ n-Nat.log 2 b ≤ d := by
    rw [← Nat.le_log_iff_pow_le Nat.one_lt_two hb.ne']
    omega
  have h₁ (d) := (profile_iff hi hy b d).1.trans (he d)
  have h₂ (d) := (profile_iff hi hy b d).2.trans (he d)
  exact ⟨⟨(h₁ _).mpr le_rfl,fun _ h => (h₁ _).mp h⟩,
    ⟨(h₂ _).mpr le_rfl,fun _ h => (h₂ _).mp h⟩⟩

theorem direct_exact (d : ℕ) :
    (SignModel (generated k x) y d ↔ n ≤ d) ∧ (Descends (generated k x) (wave y) d ↔ n ≤ d) := by
  have hl : Descends (generated k x) (wave y) d → n ≤ d := by
    intro h
    obtain ⟨F,hr,hf⟩ := h.route
    have hg : generated k y ≤ F := by
      rw [← wave_generate k y]
      exact adjoin_le_iff.mpr (Set.range_subset_iff.mpr hf)
    simpa using lower hi hy (u:=[d]) ⟨F,hr,hg⟩
  have hu : n ≤ d → SignModel (generated k x) y d :=
    fun h => sign_model hi hy le_rfl ∅ (by simp) (by simpa)
  exact ⟨⟨fun h => hl h.forget,hu⟩,⟨hl,fun h => (hu h).forget⟩⟩

end Septic.Torus
