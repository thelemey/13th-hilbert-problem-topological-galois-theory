import Septic.TorsionCentralizer
import Septic.EndoRelations
import Septic.MovingRelations

/-! Записка 49, §§5–7. Независимость по модулю постоянных
с коэффициентами в кольце естественных эндоморфизмов. -/
namespace Septic.Deformation
open Quarter WeierstrassCurve Affine IntermediateField Cubic Twist
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : F} {V : WeierstrassCurve M}

def Lifted (F : Type) [Field F] [Algebra F M] (P : Label → V.toAffine.Point) : Prop :=
  ∀ g : A7, ∃ (σ : M ≃+* M) (e : V.toAffine.Point ≃+ V.toAffine.Point),
    (∀ x : F, ∃ y : F, σ (algebraMap F M x) = algebraMap F M y) ∧
    (∀ T, axis (e T) = (axis T).map σ) ∧ (∀ T, TwoPrimary T → e T = T) ∧
    (∀ i, e (P i) = P (g • i)) ∧ ∀ T, ¬ Moves F T → ¬ Moves F (e T)

def EndoIndependent (p : F) (P : Label → Points (model p) M) : Prop :=
  ∀ c : Label → (Points (model p) M →+ Points (model p) M),
    (∀ i, Natural (c i)) → ¬ Moves F (∑ i, c i (P i)) → ∀ i, c i = 0

def Strong (F : Type) [Field F] [Algebra F M] (j : M) (P : Label → V.toAffine.Point) : Prop :=
  ∀ (p : F) (_ : algebraMap F M p = j) (h : V = (model p).baseChange M),
    EndoIndependent p (h ▸ P)

variable [CharZero F] [CharZero M] [IsAlgClosed M]

theorem strong_relations (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) {P : Label → Points (model p) M}
    (hl : Lifted F P) (hs : Moves F (∑ i, P i))
    (hv : ∃ i, Moves F (P i-P 0)) : EndoIndependent p P := by
  intro c hc hh
  let d := variations (M := M) F (model p)
  have he (T) : d T = 0 ↔ ¬ Moves F T := variations_zero hd hf T
  have ha (g : A7) : d (∑ i, c i (P (g • i))) = 0 := by
    obtain ⟨σ,e,hσ,he',ht,hp'',hm⟩ := hl g
    apply (he _).mpr
    have hu := hm _ hh
    rw [map_sum] at hu
    simpa only [fun i => (hc i).centralizes hd hf hp hp' σ hσ e he' ht (P i),hp''] using hu
  obtain ⟨i,hi⟩ := hv
  have hn : i ≠ 0 := by
    rintro rfl
    rw [sub_self] at hi
    exact not_moves_zero _ _ hi
  apply SevenRelations.endo_tests P c d ha
  · refine ⟨i,0,hn,fun j hz => ?_⟩
    have h : Natural (c j - c 0) := by
      intro σ T
      simp only [AddMonoidHom.sub_apply,hc j σ,hc 0 σ,map_sub]
    by_contra ht
    exact (he _).mp hz (h.moves hd hf hi (sub_ne_zero.mpr ht))
  · intro hz
    by_contra ht
    exact (he _).mp hz ((hc 0).moves hd hf hs ht)

end Septic.Deformation
