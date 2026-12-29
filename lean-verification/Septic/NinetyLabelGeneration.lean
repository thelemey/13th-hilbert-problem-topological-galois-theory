import Septic.NinetyFixedPencil
import Septic.NinetyDominance

/-! Записка 52. Порождение поля семью метками при переходе к композиту и сохранение уравнений. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {F B M T : Type} [Field F] [Field B] [Field M] [Field T]
    [Algebra F M] [Algebra F B] [Algebra F T] [Algebra B T] [IsScalarTower F B T]

theorem labels_generate (i : M →ₐ[F] T) {w : Label → M}
    (hw : adjoin F (Set.range w) = ⊤) (hi : adjoin B (Set.range i) = ⊤) :
    adjoin B (Set.range (i ∘ w)) = ⊤ := by
  let L := adjoin B (Set.range (i ∘ w))
  have hl : adjoin F (Set.range w) ≤ (L.restrictScalars F).comap i := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact subset_adjoin B _ (Set.mem_range_self (f:=i ∘ w) a)
  rw [hw] at hl
  apply top_le_iff.mp
  rw [← hi]
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact hl (show x ∈ (⊤ : IntermediateField F M) from True.intro)

omit [Algebra B T] [IsScalarTower F B T] in
theorem label_values (i : M →ₐ[F] T) {w : Label → M} {l : F} {s : M}
    (h : ∀ a, f (algebraMap F M l) (w a) = s) :
    ∀ a, f (algebraMap F T l) ((i ∘ w) a) = i s := by
  intro a
  rw [Function.comp_apply,← i.commutes,← h a]
  exact (map_f i.toRingHom _ _).symm

theorem product_labels [IsAlgClosed F] [CharZero F] [CharZero M]
    {l : F} {s : M} {z : Label → M} (m : Model l s z)
    {G : Type} [Group G] [Fintype G] {σ : G →* (B ≃ₐ[F] B)} (hs : Function.Injective σ)
    (ρ : G →* (M ≃ₐ[F⟮s⟯] M)) (π : G → Label → Label)
    (hρ : ∀ g a, ρ g (z a) = z (π g a)) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra F T) (_ : Algebra B T)
      (_ : IsScalarTower F B T) (r y : T) (w : Label → T),
      adjoin B (Set.range w) = ⊤ ∧ Function.Injective w ∧
      (∀ a, f (algebraMap F T l) (w a) = y) ∧ Transcendental B r ∧ finrank B⟮r⟯ T = 90 ∧
      ∀ g : G, ∃ γ : T ≃ₐ[F] T, γ r = r ∧
        (∀ a, γ (algebraMap B T a) = algebraMap B T (σ g a)) ∧ ∀ a, γ (w a) = w (π g a) := by
  obtain ⟨T,_,_,_,_,i,r,hi,_,hr,hd,ha⟩ := fixed_pencil m hs ρ
  refine ⟨T,_,_,_,inferInstance,r,i s,i ∘ z,labels_generate i m.gen hi,
    i.injective.comp m.inj,label_values i (root m.eqn),hr,hd,fun g => ?_⟩
  obtain ⟨γ,hg,hb,hm⟩ := ha g
  exact ⟨γ,hg,hb,fun a => (hm (z a)).trans (congrArg i (hρ g a))⟩

end Septic.Ninety
