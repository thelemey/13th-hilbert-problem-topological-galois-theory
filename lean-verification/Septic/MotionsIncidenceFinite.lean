import Septic.MotionsIncidenceEmbeddings
import Mathlib.FieldTheory.PrimitiveElement

/-! Записка 61. §6. Геометрические точки общего сечения вне базисного множества и вложения одного конечного поля. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z w : I → M} {H : J → MvPolynomial I k} {j : J}

def cutSolutions (H : J → MvPolynomial I k) (A : I × J → M) : Set (I → M) :=
  {z | Incident H A z ∧ ∃ q, aeval z (H q) ≠ 0}

theorem cut_pivot (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) (hw : w ∈ cutSolutions H A) : aeval w (H j) ≠ 0 := by
  obtain ⟨hw,q,hq⟩ := hw
  intro he
  exact hj (by rw [(hw.independent hq hi).eq_zero_of_aeval_eq_zero _ he,map_zero])

omit [Fintype I] in
theorem Incident.of_embedding (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (f : cutPoint k A z →ₐ[cutBase k A] M) : f ∘ cutCoords k A z ∈ cutSolutions H A := by
  let g := f.restrictScalars k
  have he : g ∘ cutMatrix k A z = A :=
    funext fun p => f.commutes (⟨A p,subset_adjoin _ _ (Set.mem_range_self p)⟩ : cutBase k A)
  have hh := h.map g
  rw [he] at hh
  refine ⟨hh,j,?_⟩
  have hu : aeval (cutCoords k A z) (H j) ≠ 0 := by
    let l : cutPoint k A z →ₐ[k] M := ((cutPoint k A z).restrictScalars k).val
    intro e
    have hl := comp_aeval_apply (cutCoords k A z) l (H j)
    rw [e,map_zero] at hl
    exact hj hl.symm
  exact ((comp_aeval_apply (cutCoords k A z) g (H j)) ▸ (map_ne_zero g).mpr hu)

theorem Incident.bijection (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) :
    Function.Bijective (fun f : cutPoint k A z →ₐ[cutBase k A] M =>
      (⟨f ∘ cutCoords k A z,h.of_embedding hj f⟩ : cutSolutions H A)) := by
  constructor
  · intro f g he
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact congrFun (congrArg Subtype.val he) i
  rintro ⟨w,hw⟩
  obtain ⟨f,hf⟩ := h.embeddings hj hw.1 (cut_pivot hj hi hw) hi
  exact ⟨f,Subtype.ext hf⟩

theorem finite_cut (H : J → MvPolynomial I k) (hi : AlgebraicIndependent k A) :
    (cutSolutions H A).Finite := by
  by_cases hn : (cutSolutions H A).Nonempty
  · obtain ⟨z,h,j,hj⟩ := hn
    letI := h.finite hj hi
    exact Set.finite_coe_iff.mp (Finite.of_surjective _ (h.bijection hj hi).2)
  rw [Set.not_nonempty_iff_eq_empty.mp hn]
  exact Set.finite_empty

theorem Incident.count [IsAlgClosed M] [CharZero M]
    (h : Incident H A z) (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A) :
    Nat.card (cutSolutions H A) = Module.finrank (cutBase k A) (cutPoint k A z) := by
  letI := h.finite hj hi
  rw [← Nat.card_congr (Equiv.ofBijective _ (h.bijection hj hi)),Nat.card_eq_fintype_card,
    AlgHom.card]

end Septic.Motions
