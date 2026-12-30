import Septic.CurveIndexSurfaceRank
import Septic.CurveIndexSurfaceFinite

/-! Записка 04. §7. Биекция точек конуса в сечении и вложений поля одной точки. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions Cost
open scoped Classical IntermediateField TensorProduct
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {m r : ℕ} {A : Fin r × J → M} {z w : Fin (m+r) → M}
    {H : J → MvPolynomial (Fin (m+r)) k} {j : J}

def coneSolutions (m : ℕ) {n : ℕ} (H : J → MvPolynomial (Fin n) k)
    (A : Fin r × J → M) (j : J) : Set (Fin n → M) :=
  {z | Meets H A z ∧ aeval z (H j) ≠ 0 ∧ Moments m z}

theorem Meets.solution (h : Meets H A z) (hj : aeval z (H j) ≠ 0) (hz : Moments m z)
    (f : fullPoint k A z →ₐ[cutBase k A] M) :
    f ∘ innerPoint (cutBase k A) z ∈ coneSolutions m H A j := by
  let y := innerPoint (cutBase k A) z
  let g := f.restrictScalars k
  let e : fullPoint k A z →ₐ[k] M := ((fullPoint k A z).restrictScalars k).val
  have he : g ∘ fullMatrix k A z = A :=
    funext fun p => f.commutes (⟨A p,subset_adjoin _ _ (Set.mem_range_self p)⟩ : cutBase k A)
  have hh := h.internal.map g
  rw [he] at hh
  refine ⟨hh,?_,?_⟩
  · have hu : aeval y (H j) ≠ 0 := by
      intro h'
      have hl := comp_aeval_apply y e (H j)
      rw [h',map_zero] at hl
      exact hj hl.symm
    change aeval (g ∘ y) (H j) ≠ 0
    exact ne_of_eq_of_ne (comp_aeval_apply y g (H j)).symm ((map_ne_zero g).mpr hu)
  intro i
  have hu : ∑ l, y l ^ (i.val+1) = 0 := by
    apply e.injective
    rw [map_sum,map_zero]
    simp only [map_pow]
    exact hz i
  simpa only [map_sum,map_pow,map_zero,Function.comp_apply] using congrArg f hu

theorem Meets.count [IsAlgClosed M] [CharZero M]
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hz : Moments m z) (hi : AlgebraicIndependent k A)
    (hp : ∀ D : IntermediateField k M, IsAlgClosed D → (coneIdeal D m r).IsPrime) :
    Nat.card (coneSolutions m H A j) = Module.finrank (cutBase k A) (fullPoint k A z) := by
  letI := h.finite hj hi (by rw [h.cone_rank hj hz hi,mk_fin])
  let u := fun f : fullPoint k A z →ₐ[cutBase k A] M =>
    (⟨f ∘ innerPoint (cutBase k A) z,h.solution hj hz f⟩ : coneSolutions m H A j)
  have hu : Function.Bijective u := by
    constructor
    · intro f g he
      apply adjoin_algHom_ext
      rintro _ ⟨i,rfl⟩
      exact congrFun (congrArg (fun t : coneSolutions m H A j => t.val) he) i
    rintro ⟨w,hw,hj',hw'⟩
    obtain ⟨f,hf⟩ := h.conjugates hj hw hj' hz hw' hi hp
    exact ⟨f,Subtype.ext hf⟩
  rw [← Nat.card_congr (Equiv.ofBijective u hu),Nat.card_eq_fintype_card,AlgHom.card]

end Septic.CurveIndex
