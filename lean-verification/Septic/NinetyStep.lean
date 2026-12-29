import Septic.NinetyGeneralSection
import Septic.NinetyLabelDescent
import Septic.NinetyGenus

/-! Записка 52. Шаг степени 90 над произвольным A₇-расширением полей функций, включая заданное отождествление групп. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k E P : Type} [Field k] [Field E] [Field P] [Algebra k E] [Algebra E P]
    [Algebra k P] [IsScalarTower k E P] [IsGalois E P] (α : A7 ≃* (P ≃ₐ[E] P))

def Step (k : Type) [Field k] [Algebra k E] [Algebra k P] [IsScalarTower k E P]
    (α : A7 ≃* (P ≃ₐ[E] P)) : Prop :=
  ∃ (N : IntermediateField P (AlgebraicClosure P)) (R : IntermediateField E N)
    (π : A7 ≃* (N ≃ₐ[R] N)) (l : k) (w : Label → N) (s : labelField k w),
    finrank E R = 90 ∧ finrank P N = 90 ∧ MeetInBase E P R N ∧
    adjoin R (Set.range (algebraMap P N)) = ⊤ ∧ IsGalois R N ∧
    (∀ g a, π g (algebraMap P N a) = algebraMap P N (α g a)) ∧
    (∀ g i, π g (w i) = w (g • i)) ∧ adjoin P (Set.range w) = ⊤ ∧
    Model l s (labelIn k w) ∧ FullCover k s (labelIn k w) ∧ gapGenus k (labelField k w) = 136

theorem step [IsAlgClosed k] [CharZero k] [Algebra ℚ k]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hf : (⊤ : IntermediateField k P).FG) : Step k α := by
  letI : CharZero P := charZero_of_injective_algebraMap (algebraMap k P).injective
  let τ : A7 →* (P ≃ₐ[k] P) := {
    toFun g := (α g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  have hi : Function.Injective τ := fun _ _ he =>
    α.injective (AlgEquiv.ext (fun a => DFunLike.congr_fun he a))
  obtain ⟨N,l,y,w,h⟩ := general_section hk hf hi
  obtain ⟨R,π,hd,hd',hm,hg,hG,hπ,hw⟩ := h.descent α (fun _ _ => rfl)
  obtain ⟨s,_,m⟩ := h.curve
  letI : CharZero (labelField k w) :=
    charZero_of_injective_algebraMap (algebraMap k (labelField k w)).injective
  exact ⟨N,R,π,l,w,s,hd,hd',hm,hg,hG,hπ,hw,h.gen,m,m.properties,m.genus⟩

end Septic.Ninety
