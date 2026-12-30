import Septic.CurveIndexOrbitNewton

/-! Записка 04. §§4, 7. Равенство идеалов степенных сумм и пяти коэффициентов. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {j d : ℕ} {I : Ideal (RootVars k)}

noncomputable def momentIdeal (k : Type) [Field k] (j : ℕ) : Ideal (RootVars k) :=
  Ideal.span (psum (Fin 7) k '' {d | chosen j d})

theorem momentIdeal_le :
    momentIdeal k j ≤ I ↔ ∀ d, chosen j d → psum (Fin 7) k d ∈ I := by
  rw [momentIdeal,Ideal.span_le]
  exact ⟨fun h n hn => h ⟨n,hn,rfl⟩,by rintro h _ ⟨n,hn,rfl⟩;exact h n hn⟩

theorem moments_vanish {M : Type} [CommRing M] [Algebra k M] (t : Fin 7 → M) :
    momentIdeal k j ≤ RingHom.ker (aeval t : RootVars k →ₐ[k] M) ↔
      ∀ d, chosen j d → ∑ i, t i ^ d = 0 := by
  rw [momentIdeal_le]
  simp only [RingHom.mem_ker,psum,map_sum,map_pow,aeval_X]

theorem moment_ideal_eq (k : Type) [Field k] [CharZero k] (hj : j = 1 ∨ j = 2) :
    momentIdeal k j = sparseIdeal k j := by
  apply le_antisymm
  · apply momentIdeal_le.mpr
    intro i hi
    exact (chosen_equiv hj (.inl (sparse_esymm.mp le_rfl)) hi).2
  apply sparse_esymm.mpr
  intro i hi
  exact (chosen_equiv hj (.inr (momentIdeal_le.mp le_rfl)) hi).1

theorem moment_one (k : Type) [Field k] :
    momentIdeal k 1 = Ideal.span (psum (Fin 7) k '' {1,2,3,4,5}) := by
  have he : {d | chosen 1 d} = ({1,2,3,4,5} : Set ℕ) := by
    ext d
    simp only [Set.mem_setOf,chosen,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  rw [momentIdeal,he]

theorem moment_two (k : Type) [Field k] :
    momentIdeal k 2 = Ideal.span (psum (Fin 7) k '' {1,2,3,4,6}) := by
  have he : {d | chosen 2 d} = ({1,2,3,4,6} : Set ℕ) := by
    ext d
    simp only [Set.mem_setOf,chosen,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  rw [momentIdeal,he]

end Septic.CurveIndex
