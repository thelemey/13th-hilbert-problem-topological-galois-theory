import Septic.CurveIndexPencilSectionDescent
import Septic.NinetyStep

/-! Записка 04. §7. Точная степень, полное сохранение группы и отождествление цели. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Ninety IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k E P : Type} [Field k] [Field E] [Field P] [Algebra k E] [Algebra E P]
    [Algebra k P] [IsScalarTower k E P] [IsGalois E P] (α : A7 ≃* (P ≃ₐ[E] P))

def PencilStep (k : Type) [Field k] [Algebra k E] [Algebra k P] [IsScalarTower k E P]
    (j : ℕ) (α : A7 ≃* (P ≃ₐ[E] P)) : Prop :=
  ∃ (N : IntermediateField P (AlgebraicClosure P)) (R : IntermediateField E N)
    (π : A7 ≃* (N ≃ₐ[R] N)) (w : Label → N) (s : labelField k w),
    finrank E R = pencilDegree j ∧ finrank P N = pencilDegree j ∧ MeetInBase E P R N ∧
    adjoin R (Set.range (algebraMap P N)) = ⊤ ∧ IsGalois R N ∧
    (∀ g a, π g (algebraMap P N a) = algebraMap P N (α g a)) ∧
    (∀ g i, π g (w i) = w (g • i)) ∧ adjoin P (Set.range w) = ⊤ ∧
    PencilModel k j s (labelIn k w) ∧
    (∀ g i, π g (lifted j w i) = lifted j w (g • i)) ∧
    ∃ (ρ : A7 →* (labelField k w ≃ₐ[k] labelField k w)) (H : Valuation (labelField k w) ℤᵐ⁰ → ℤ),
      ProjectiveModel k j (lifted j (labelIn k w)) ρ H ∧
      ∀ g (a : labelField k w), π g a = (ρ g a : N)

theorem pencil_step [IsAlgClosed k] [CharZero k] [Algebra ℚ k]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hf : (⊤ : IntermediateField k P).FG) {j : ℕ} (hj : j = 1 ∨ j = 2) : PencilStep k j α := by
  letI : CharZero P := charZero_of_injective_algebraMap (algebraMap k P).injective
  let τ : A7 →* (P ≃ₐ[k] P) := {
    toFun g := (α g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  have hi : Function.Injective τ := fun _ _ he =>
    α.injective (AlgEquiv.ext (fun a => DFunLike.congr_fun he a))
  obtain ⟨N,y,w,h⟩ := pencil_section hk hf hi hj
  obtain ⟨R,π,hd,hd',hm,hg,hG,hπ,hw⟩ := h.descent α (fun _ _ => rfl)
  obtain ⟨s,_,m⟩ := h.model
  letI : CharZero (labelField k w) :=
    charZero_of_injective_algebraMap (algebraMap k (labelField k w)).injective
  obtain ⟨ρ,H,r⟩ := m.realization
  refine ⟨N,R,π,w,s,hd,hd',hm,hg,hG,hπ,hw,h.gen,m,?_,ρ,H,r,?_⟩
  · intro g i
    unfold lifted liftMark
    split <;> simp only [map_div₀,map_pow,map_add,map_one,hw]
  intro g a
  let L := labelField k w
  let u := lifted j (labelIn k w)
  let φ := (π g).toAlgHom.toRingHom.comp L.val.toRingHom
  let ψ := L.val.toRingHom.comp (ρ g).toAlgHom.toRingHom
  have hc (c : k) : φ (algebraMap k L c) = ψ (algebraMap k L c) := by
    change π g (L.val (algebraMap k L c)) = L.val (ρ g (algebraMap k L c))
    rw [L.val.commutes,(ρ g).commutes,L.val.commutes,
      IsScalarTower.algebraMap_apply k P N,hπ,IsScalarTower.algebraMap_apply k E P,(α g).commutes]
  have hu (i : Label) : φ (u i) = ψ (u i) := by
    change π g (L.val (lifted j (labelIn k w) i)) =
      L.val (ρ g (lifted j (labelIn k w) i))
    have hl (l) : L.val (lifted j (labelIn k w) l) = lifted j w l :=
      congrFun (lift_image L.val.toRingHom j (labelIn k w)) l
    rw [r.equivariant,hl,hl]
    change π g (lifted j w i) = lifted j w (g • i)
    unfold lifted liftMark
    split <;> simp only [map_div₀,map_pow,map_add,map_one,hw]
  change φ a = ψ a
  refine generated_fixed φ ψ r.generates hc ?_ a
  rintro _ ⟨i,rfl⟩
  exact (map_div₀ φ (u i) (u 0)).trans
    ((congrArg₂ (· / ·) (hu i) (hu 0)).trans (map_div₀ ψ (u i) (u 0)).symm)

end Septic.CurveIndex
