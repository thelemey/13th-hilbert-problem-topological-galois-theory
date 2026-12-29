import Septic.OrbitSpan

/-! Записка 49, §7. Для двух разделённых коротких моделей
две независимые семёрки вместе порождают четырнадцать полных
групп точек разностями одновременных сопряжений. -/
namespace Septic.Density
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist Deformation
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]

abbrev models (U V : WeierstrassCurve F) : Label ⊕ Label → WeierstrassCurve F :=
  Sum.elim (fun _ => U) (fun _ => V)

noncomputable def fourteen {U V : WeierstrassCurve F}
    (P : Label → Points U M) (Q : Label → Points V M) : Family (models U V) M
  | .inl i => P i
  | .inr i => Q i

def DisjointMaps (U V : WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] : Prop :=
  ∀ f : Points U M →+ VariationSpace V M, ModMap f → f = 0

theorem joint_fourteen {U V : WeierstrassCurve F}
    {P : Label → Points U M} {Q : Label → Points V M}
    (hp : ClassIndependent P) (hq : ClassIndependent Q)
    (hu : DisjointMaps U V M) (hv : DisjointMaps V U M) : Joint (fourteen P Q) := by
  rintro (j|j) c ⟨hc,he⟩ <;> rw [Fintype.sum_sum_type] at he
  · have hh (i : Label) : c (.inr i) = 0 := hv _ (hc _)
    have hl := hp (fun i => c (.inl i)) (fun i => hc _) (by
      simp only [hh,AddMonoidHom.zero_apply,Finset.sum_const_zero,add_zero] at he
      exact he)
    exact Sum.rec hl hh
  · have hh (i : Label) : c (.inl i) = 0 := hu _ (hc _)
    have hr := hq (fun i => c (.inr i)) (fun i => hc _) (by
      simp only [hh,AddMonoidHom.zero_apply,Finset.sum_const_zero,zero_add] at he
      exact he)
    exact Sum.rec hh hr

variable [CharZero F] [CharZero M] [IsAlgClosed M] {p q : F}

theorem model_doubles (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) : Doubles (model p) M := by
  obtain ⟨x,y,h,hx,_⟩ := general_point hd hp hp'
  refine ⟨⟨Point.some h,x,rfl,hx⟩,fun P hm => ?_⟩
  rw [← two_smul ℕ]
  exact model_multiple hd hf hp hp' hm (by decide)

theorem generate_fourteen (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) (hq : q ≠ 0) (hq' : q ≠ 1728)
    {P : Label → Points (model p) M} {Q : Label → Points (model q) M}
    (hP : ClassIndependent P) (hQ : ClassIndependent Q)
    (hu : DisjointMaps (model p) (model q) M) (hv : DisjointMaps (model q) (model p) M) :
    Generates (fourteen P Q) := by
  apply (joint_fourteen hP hQ hu hv).generates hd hf
  · rintro (_|_)
    · exact no_fixed hd hf hp hp'
    · exact no_fixed hd hf hq hq'
  · rintro (_|_)
    · exact model_doubles hd hf hp hp'
    · exact model_doubles hd hf hq hq'

end Septic.Density
