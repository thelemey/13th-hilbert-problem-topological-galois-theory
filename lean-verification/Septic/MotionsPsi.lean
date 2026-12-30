import Septic.MotionsSpecialize
import Septic.MotionsImageDegree

/-! Записка 61. §4. Отождествление произведения на общем слое с минимальным многочленом над M(t). -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

noncomputable def psiAt (n : ℕ) (f P : M[X]) (t : Ω) : Polynomial M⟮t⟯ :=
  (psi n f P).map (aeval (1-AdjoinSimple.gen M t)⁻¹).toRingHom

theorem map_psiAt (n : ℕ) (f P : M[X]) (t : Ω) :
    (psiAt n f P t).map (algebraMap M⟮t⟯ Ω) =
      (psi n f P).map (aeval (1-t)⁻¹).toRingHom := by
  rw [psiAt,Polynomial.map_map]
  apply congrArg (fun g : M[X] →+* Ω => (psi n f P).map g)
  apply RingHom.ext
  intro r
  exact (aeval_algHom_apply M⟮t⟯.val (1-AdjoinSimple.gen M t)⁻¹ r).symm

namespace Family
variable (h : Family k n m f)
include h

theorem pencil_generic (hz : Transcendental M z) :
    aeval z f / z^n ≠ 1 ∧ z ∈ (pencilPoly n f (aeval z f / z^n)).roots := by
  have ht : aeval z f / z^n ≠ 1 := fun e => h.first_transcendental hz (e.symm ▸ isAlgebraic_one)
  have hn := ne_zero_of_natDegree_gt ((h.pos.trans h.lt).trans_eq (h.pencil_degree ht).1.symm)
  refine ⟨ht,(mem_roots hn).mpr ?_⟩
  have h0 : z ≠ 0 := fun e => hz (e.symm ▸ isAlgebraic_zero)
  rw [IsRoot,pencil_eval,div_mul_cancel₀ _ (pow_ne_zero _ h0),sub_self]

theorem psi_minpoly [CharZero M] [IsAlgClosed Ω] (hz : Transcendental M z)
    (hp : 0 < P.natDegree) :
    psiAt n f P (aeval z f / z^n) = minpoly M⟮aeval z f / z^n⟯ (aeval z P) := by
  let t := aeval z f / z^n
  obtain ⟨ht,hr⟩ := h.pencil_generic hz
  obtain ⟨x,hx⟩ := h.enumerate_pencil ht
  have he : (psiAt n f P t).map (algebraMap M⟮t⟯ Ω) = factorPoly (fun i => aeval (x i) P) :=
    (map_psiAt n f P t).trans (h.specialize_psi ht hx P)
  have hd := h.image_degree hz hp
  have hi := minpoly.ne_zero_iff.mp
    (ne_zero_of_natDegree_gt ((h.pos.trans h.lt).trans_eq hd.symm))
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
  · apply (monic_map_iff (f:=algebraMap M⟮t⟯ Ω)).mp
    rw [he]
    exact monic_prod_X_sub_C _ _
  · apply minpoly.dvd
    rw [← eval_map_algebraMap,he,factorPoly,eval_prod]
    rw [← hx] at hr
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hr
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [eval_sub,eval_X,eval_C,hi,sub_self]
  rw [← natDegree_map (algebraMap M⟮t⟯ Ω),he,factorPoly,natDegree_finset_prod_X_sub_C_eq_card,
    Finset.card_univ,Fintype.card_fin,hd]

end Family

end Septic.Motions
