import Septic.PriceProductShift

/-! Записка 58. §8. Рост произведения подпространств над полем без собственных промежуточных полей. -/
namespace Septic.Price
open Module Submodule
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {A B : Submodule K L}

def NoMiddle (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ R : Subalgebra K L, R = ⊥ ∨ R = ⊤

theorem no_shift (h : NoMiddle K L) (ha : (1:L) ∈ A)
    (ht : A ≠ ⊤) (hs : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A) : finrank K B ≤ 1 := by
  let R : Subalgebra K L := {
    carrier := {t | ∀ x ∈ A, x*t ∈ A}
    algebraMap_mem' := fun c x hx => by
      rw [mul_comm,← Algebra.smul_def];exact A.smul_mem c hx
    zero_mem' := fun x _ => by rw [mul_zero];exact A.zero_mem
    one_mem' := fun x hx => by rwa [mul_one]
    add_mem' := fun {y z} hy hz x hx => by
      rw [mul_add];exact A.add_mem (hy x hx) (hz x hx)
    mul_mem' := fun {y z} hy hz x hx => by rw [← mul_assoc];exact hz _ (hy x hx) }
  have hb : B ≤ R.toSubmodule := fun y hy x hx => hs x hx y hy
  rcases h R with he|he
  · rw [he] at hb
    exact (Submodule.finrank_mono hb).trans_eq (Subalgebra.finrank_bot (F:=K) (E:=L))
  exfalso
  apply ht
  apply top_le_iff.mp
  intro x _
  have hx : x ∈ R := by rw [he];trivial
  have hh : 1*x ∈ A := hx _ ha
  rwa [one_mul] at hh

omit [FiniteDimensional K L] in
theorem left_subproduct (A : Submodule K L) (hb : (1:L) ∈ B) : A ≤ A*B :=
  fun x hx => by simpa only [mul_one] using mul_mem_mul hx hb

theorem product_growth (h : NoMiddle K L) (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (ht : A*B ≠ ⊤) : finrank K A + finrank K B ≤ finrank K (A*B) + 1 := by
  generalize he : finrank K B = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hs : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A
    · have hp := left_subproduct A hb
      exact Nat.add_le_add (Submodule.finrank_mono hp)
        (he ▸ no_shift h ha (fun hA => ht (top_le_iff.mp (hA.ge.trans hp))) hs)
    obtain ⟨x,hx,y,hy,hn⟩ : ∃ x ∈ A, ∃ y ∈ B, x*y ∉ A := by
      by_contra! hneg
      exact hs hneg
    obtain ⟨C,D,hc,hd,hl,hr,hu⟩ := product_shift ha hb hx hy hn
    have hh : C*D ≠ ⊤ := fun he => ht (top_le_iff.mp (he.ge.trans hl))
    have hm := ih (finrank K D) (hu.trans_eq he) hc hd hh rfl
    have := Submodule.finrank_mono hl
    omega

end Septic.Price
