import Septic.NinetyProducts
import Septic.NinetyTransit

/-! Записка 52. Ковариант из отмеченных троек. Единственный многочлен обслуживает все семь меток. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Equiv MulAction
variable [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M]
variable {H : Subgroup (Perm Label)} {T : Label → Finset (Label × Label)}

def Stable (H : Subgroup (Perm Label)) (T : Label → Finset (Label × Label)) : Prop :=
  ∀ g ∈ H, ∀ i j r, (j,r) ∈ T i ↔ (g j,g r) ∈ T (g i)

omit [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M] in
theorem move (ht : Stable H T) {g : Perm Label} (hg : g ∈ H)
    {σ : M ≃ₐ[k⟮s⟯] M} (hσ : ∀ i, σ (z i) = z (g i)) (i : Label) :
    σ (products (T i) z) = products (T (g i)) z := by
  simp only [products,map_sum,map_mul,hσ]
  refine sum_bij (fun p _ => (g p.1,g p.2)) (fun p hp => (ht _ hg i p.1 p.2).mp hp)
    ?_ ?_ (fun _ _ => rfl)
  · intro p _ q _ he
    exact Prod.ext (g.injective (congrArg Prod.fst he)) (g.injective (congrArg Prod.snd he))
  · rintro ⟨j,r⟩ hh
    exact ⟨(g.symm j,g.symm r),(ht g hg i _ _).mpr (by simpa),by simp⟩

variable (h : CurveField k M) (hs : Transcendental k s)
    (hp : sevenPolynomial z = poly (algebraMap k M l) s) (hi : Function.Injective z)
    (ht : Stable (group k s z) T)
include h hs hp hi ht

omit [CharZero M] [IsAlgClosed k] in
theorem product_field (i : Label) : products (T i) z ∈ k⟮z i⟯ := by
  haveI := finite_parameter h.fg h.trdeg hs
  have hl : k⟮s⟯ ≤ k⟮z i⟯ := adjoin_simple_le_iff.mpr ((root hp i) ▸ in_field l (z i))
  have hh : k⟮s⟯⟮z i⟯.restrictScalars k = k⟮z i⟯ := by
    rw [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr hl]
  rw [← hh]
  change products (T i) z ∈ k⟮s⟯⟮z i⟯
  rw [← IsGalois.fixedField_fixingSubgroup k⟮s⟯⟮z i⟯,fixing_simple,mem_fixedField_iff]
  intro σ hσ
  obtain ⟨g,hg,hg'⟩ := permuting hp hi σ
  have he : g i = i := hi ((hg' i).symm.trans (mem_stabilizer_iff.mp hσ))
  rw [move ht hg hg',he]

theorem colors :
    ∃ P : k[X], P.natDegree ≤ 2 ∧ IsIntegral ℤ (P.coeff 2) ∧
      ∀ i, aeval (z i) P = products (T i) z := by
  have hx := trans_of_value ((root hp 0).symm ▸ hs :
    Transcendental k (f (algebraMap k M l) (z 0)))
  obtain ⟨P,hP,hd,hc⟩ := products_polynomial h hx
    (fun j => (root hp j).trans (root hp 0).symm) (product_field h hs hp hi ht 0)
  refine ⟨P,hd,hc,fun i => ?_⟩
  letI := transitive h hs hp hi
  obtain ⟨g,hg⟩ := exists_smul_eq (group k s z) (0 : Label) i
  obtain ⟨σ,hσ⟩ := member.mp g.property
  have he : (g : Perm Label) 0 = i := hg
  rw [← he,← move ht g.property hσ,← hP,← hσ]
  exact aeval_algHom_apply (σ.restrictScalars k).toAlgHom _ _

end Septic.Ninety
