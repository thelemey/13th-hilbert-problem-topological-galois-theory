import Septic.StableFunction

/-! Записка 49, §7. Совместное порождение всех групп точек,
включая постоянные. Прообраз по всем разностям сопряжений
автоматически инвариантен. -/
namespace Septic.Density
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist Deformation
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F}

noncomputable def differences (H : AddSubgroup (Family W M)) : AddSubgroup (Family W M) where
  carrier := {x | ∀ σ : M →ₐ[F] M, act W σ x - x ∈ H}
  zero_mem' := by intro σ; simp
  add_mem' := by
    intro x y hx hy σ
    rw [map_add,add_sub_add_comm]
    exact H.add_mem (hx σ) (hy σ)
  neg_mem' := by
    intro x hx σ
    rw [map_neg,neg_sub_neg]
    simpa using H.neg_mem (hx σ)

theorem differences_stable (hf : algebraicClosure F M = ⊥)
    (H : AddSubgroup (Family W M)) : Stable (differences H) := by
  constructor
  · intro i P hp σ
    rw [act_single,fixes hf hp,sub_self]
    exact H.zero_mem
  intro τ x hx σ
  have he : act W σ (act W τ x) = act W (σ.comp τ) x :=
    funext fun _ => Point.map_map ..
  rw [he]
  simpa using H.sub_mem (hx (σ.comp τ)) (hx τ)

def Generates (X : Family W M) : Prop :=
  AddSubgroup.closure (Set.range fun σ : M →ₐ[F] M => act W σ X - X) = ⊤

def Joint [Fintype ι] (X : Family W M) : Prop := ∀ j c, Relation X j c → ∀ i, c i = 0

def Doubles (W : WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] : Prop :=
  (∃ P : Points W M, Moves F P) ∧ ∀ P : Points W M, Moves F P → Moves F (P+P)

variable [Fintype ι] [IsAlgClosed M]

theorem Joint.stable_top (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hfix : ∀ i, NoFixed (W i) M) {X : Family W M} (h : Joint X)
    {H : AddSubgroup (Family W M)} (hs : Stable H) (hx : X ∈ H) : H = ⊤ := by
  by_contra hn
  obtain ⟨s,j,hp,_,he⟩ := minimal H hn
  have hu : projected H s ≠ ⊤ := by
    intro hh
    exact hp fun x => (show x ∈ projected H s by rw [hh]; trivial)
  have hr (σ : M →ₐ[F] M) : act W σ X - X ∈ projected H s :=
    ⟨_,H.sub_mem (hs.invariant σ _ hx) hx,fun _ _ => rfl⟩
  obtain ⟨c,hc,hnc⟩ := (hs.project s).relation hd hf hu j (complete_one he) (hfix j) hr
  exact hnc (h j c hc)

theorem Joint.generates (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hfix : ∀ i, NoFixed (W i) M) (hdbl : ∀ i, Doubles (W i) M)
    {X : Family W M} (h : Joint X) : Generates X := by
  let H := AddSubgroup.closure (Set.range fun σ : M →ₐ[F] M => act W σ X - X)
  have hx : X ∈ differences H :=
    fun σ => AddSubgroup.subset_closure (Set.mem_range_self σ)
  have ht := h.stable_top hd hf hfix (differences_stable hf H) hx
  have hh (i : ι) (P : Points (W i) M) (σ : M →ₐ[F] M) :
      singlePoint W M i (Point.map σ P-P) ∈ H := by
    have hu : singlePoint W M i P ∈ differences H := by rw [ht]; trivial
    rw [map_sub,← act_single]
    exact hu σ
  apply top_unique
  intro x _
  rw [← Finset.univ_sum_single x]
  apply H.sum_mem
  intro i _
  by_cases hm : Moves F (x i)
  · obtain ⟨σ,hσ⟩ := point_conjugacy hd hm ((hdbl i).2 _ hm)
    have hu := hh i (x i) σ
    rw [hσ,add_sub_cancel_right] at hu
    exact hu
  obtain ⟨P,hP⟩ := (hdbl i).1
  obtain ⟨σ,hσ⟩ := point_conjugacy hd hP (moves_add hd hf hP hm)
  have hu := hh i P σ
  rw [hσ,add_sub_cancel_left] at hu
  exact hu

end Septic.Density
