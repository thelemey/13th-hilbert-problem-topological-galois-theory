import Septic.TorusUnion

/-! Записка 57. §5. Замкнутость относительно присоединения функций d аргументов. Минимальность и идемпотентность. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {A B D E F K L : IntermediateField k Ω} {n m d : ℕ} {u v : List ℕ}

theorem parameters (ht : Algebra.trdeg k D ≤ d) :
    ∃ y : Fin d → D, Algebra.IsAlgebraic (adjoin k (Set.range y)) D := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k D
  have hh : Cardinal.mk s ≤ Cardinal.mk (Fin d) := by
    rwa [hb.cardinalMk_eq_trdeg,Cardinal.mk_fin]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hh
  let y : Fin d → D := Function.extend e Subtype.val (fun _ => 0)
  have he : Set.range (Subtype.val : s → D) ⊆ Set.range y := by
    rintro _ ⟨a,rfl⟩
    exact ⟨e a,e.injective.extend_apply _ _ a⟩
  have hs := hb.isAlgebraic
  refine ⟨y,⟨fun x => ?_⟩⟩
  exact IsAlgebraic.tower_top_of_subalgebra_le
    ((Algebra.adjoin_mono he).trans (algebra_adjoin_le_adjoin k _))
    (Algebra.IsAlgebraic.isAlgebraic x)

theorem reduce_arguments (ht : Algebra.trdeg k D ≤ d) {x : Ω} (hx : IsAlgebraic D x) :
    ∃ y : Fin d → Ω, Set.range y ⊆ D ∧ IsAlgebraic (adjoin k (Set.range y)) x := by
  obtain ⟨y,hy⟩ := parameters ht
  let T := adjoin k (Set.range y)
  have ha : IsAlgebraic T x := hx.isIntegral.trans_isAlgebraic T
  refine ⟨Subtype.val ∘ y,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (y i).property
  rw [Set.range_comp,← lift_adjoin]
  exact (algebraic_lift T x).mpr ha

def ClosedAt (K : IntermediateField k Ω) (d : ℕ) : Prop :=
  ∀ D : IntermediateField k Ω, D ≤ K → Algebra.trdeg k D ≤ d →
    ∀ x : Ω, IsAlgebraic D x → x ∈ K

theorem closed (K : IntermediateField k Ω) (d : ℕ) : ClosedAt (closure K d) d := by
  intro D hd ht x hx
  obtain ⟨y,hy,he⟩ := reduce_arguments ht hx
  obtain ⟨E,hE,hf⟩ := finite_inside (Set.finite_range y) (K:=K) (d:=d)
    (fun z hz => hd (hy hz))
  have hr := trdeg_generators k y
  rw [Cardinal.mk_fin] at hr
  have hm : Move E (E ⊔ k⟮x⟯) d := ⟨_,adjoin_le_iff.mpr hf,hr,x,he,rfl⟩
  have hb : Bounded E (E ⊔ k⟮x⟯) d := ⟨[d],by simp,.cons hm (.nil _)⟩
  exact (hE.trans hb).inside ((show k⟮x⟯ ≤ E ⊔ k⟮x⟯ from le_sup_right)
    (mem_adjoin_simple_self k x))

theorem ClosedAt.contains (h : ClosedAt B d) (he : E ≤ B)
    (hu : ∀ i ∈ u, i ≤ d) (hr : Route E F u) : F ≤ B := by
  induction hr with
  | nil => exact he
  | cons a _ ih =>
    apply ih _ (fun i hi => hu i (List.mem_cons_of_mem _ hi))
    obtain ⟨D,hd,ht,x,hx,rfl⟩ := a.mono (hu _ (List.mem_cons_self ..))
    exact sup_le he (adjoin_simple_le_iff.mpr (h D (hd.trans he) ht x hx))

theorem ClosedAt.least (h : ClosedAt B d) (he : E ≤ B) : closure E d ≤ B := by
  rintro x ⟨F,⟨u,hu,hr⟩,hx⟩
  exact h.contains he hu hr hx

theorem closure_idem (E : IntermediateField k Ω) (d : ℕ) :
    closure (closure E d) d = closure E d :=
  le_antisymm ((closed E d).least le_rfl) (Bounded.refl _ _).inside

end Septic.Torus
