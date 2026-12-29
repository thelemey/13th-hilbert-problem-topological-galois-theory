import Septic.HasseTraceResidue

/-! Записка 55. §6. Остаточное поле не меняется в конечном сепарабельном расширении, если два образующих отделяют выбранное вложение после редукции. -/
namespace Septic.HasseWitt
open IsLocalRing
variable {A k Ω : Type} [Field A] [Field k] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} [Algebra k (Resid V)]
open IntermediateField
open scoped IntermediateField
variable [IsAlgClosed Ω] {x y : Ω} {r s : Resid V}

def IsolatedPair (A : Type) [Field A] [Algebra A Ω] (V : ValuationSubring Ω)
    (x y : Ω) (r s : Resid V) : Prop :=
  let L := A⟮x,y⟯
  let X : L := ⟨x,subset_adjoin A _ (Set.mem_insert _ _)⟩
  let Y : L := ⟨y,subset_adjoin A _ (Set.mem_insert_of_mem _ rfl)⟩
  ∀ σ : L →ₐ[A] Ω, Reduces V (σ X) r → Reduces V (σ Y) s → σ X = x ∧ σ Y = y

omit [IsAlgClosed Ω] in
theorem IsolatedPair.unique (h : IsolatedPair A V x y r s)
    (σ : A⟮x,y⟯ →ₐ[A] Ω) (X Y : A⟮x,y⟯) (hX : X.val = x) (hY : Y.val = y)
    (hx : Reduces V (σ X) r) (hy : Reduces V (σ Y) s) : σ = A⟮x,y⟯.val := by
  let X' : A⟮x,y⟯ := ⟨x,subset_adjoin A _ (Set.mem_insert _ _)⟩
  let Y' : A⟮x,y⟯ := ⟨y,subset_adjoin A _ (Set.mem_insert_of_mem _ rfl)⟩
  rw [show X = X' from Subtype.ext hX] at hx
  rw [show Y = Y' from Subtype.ext hY] at hy
  obtain ⟨he,hf⟩ := h σ hx hy
  apply adjoin_algHom_ext A
  rintro _ (rfl|hz)
  · exact he
  obtain rfl := Set.mem_singleton_iff.mp hz
  exact hf

theorem BaseResidue.of_isolated [Infinite k] [FiniteDimensional A A⟮x,y⟯]
    [Algebra.IsSeparable A A⟮x,y⟯] (hb : BaseResidue A k V) (hl : BaseLifts A k V)
    (hx : Reduces V x r) (hy : Reduces V y s)
    (hr : ∃ a : A, Reduces V (algebraMap A Ω a) r)
    (hs : ∃ b : A, Reduces V (algebraMap A Ω b) s)
    (h : IsolatedPair A V x y r s) : BaseResidue A⟮x,y⟯ k V := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb'⟩ := hs
  let L := A⟮x,y⟯
  let X : L := ⟨x,subset_adjoin A _ (Set.mem_insert _ _)⟩
  let Y : L := ⟨y,subset_adjoin A _ (Set.mem_insert_of_mem _ rfl)⟩
  have hx' : Reduces V (L.val (X - algebraMap A L a)) 0 := by
    rw [map_sub,AlgHom.commutes]
    simpa only [sub_self] using hx.sub ha
  have hy' : Reduces V (L.val (Y - algebraMap A L b)) 0 := by
    rw [map_sub,AlgHom.commutes]
    simpa only [sub_self] using hy.sub hb'
  have hu (σ : L →ₐ[A] Ω) (h₁ : Reduces V (σ (X-algebraMap A L a)) 0)
      (h₂ : Reduces V (σ (Y-algebraMap A L b)) 0) : σ = L.val := by
    apply h.unique σ X Y rfl rfl
    · simpa only [map_sub,AlgHom.commutes,sub_add_cancel,zero_add] using h₁.add ha
    simpa only [map_sub,AlgHom.commutes,sub_add_cancel,zero_add] using h₂.add hb'
  obtain ⟨z,hz⟩ := isolate L.val hl hx' hy' hu
  intro w t hw
  obtain ⟨d,hd⟩ := trace_lift_all L.val hz hl (w:=w) hw
  exact hb d t hd

end Septic.HasseWitt
