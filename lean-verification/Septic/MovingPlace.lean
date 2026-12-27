import Septic.ParameterPlace
import Septic.TwoCharts

/-! Записка 44, §§4–6. Специализируем второй параметр, сохраняя
трансцендентность первого. В поле вычетов применима лемма 3
одновременно ко всем подмножествам неподвижного блока. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] {p e : M} {t : Label → F}

def MovingLimit {N : Type} [Field N] (u : Label → N) (v : N) : Prop :=
  Function.Injective u ∧ (∀ i, u i ≠ v) ∧
  ∀ s : Finset Label, 2 ≤ s.card → s.card ≤ 6 → ¬ Hamiltonian (repeated s u v)

theorem moving_limit [CharZero F] [CharZero M] (ht : Function.Injective t)
    (hp : Transcendental F p) : MovingLimit (algebraMap F M ∘ t) p := by
  refine ⟨(algebraMap F M).injective.comp ht,fun i h => hp ?_,fun _ hs hr h =>
    hp (moving_algebraic hs hr ht.injOn h)⟩
  rw [← h]
  exact isAlgebraic_algebraMap _

theorem moving_place [CharZero F] (ht : Function.Injective t)
    (hp : Transcendental F p) (he : Transcendental F⟮p⟯ e) :
    ∃ (V : ValuationSubring M) (u : Label → Resid V) (v : Resid V),
      CharZero (Resid V) ∧ (∀ i, Reduces V (algebraMap F M (t i)) (u i)) ∧
      Reduces V p v ∧ Reduces V e 0 ∧ MovingLimit u v := by
  obtain ⟨V,j,hj,hz⟩ := parameter_place he
  let r := j.comp (algebraMap F F⟮p⟯)
  letI : Algebra F (Resid V) := r.toAlgebra
  letI : CharZero (Resid V) := residue_charZero r
  let a : F⟮p⟯ := ⟨p,mem_adjoin_simple_self F p⟩
  let f : F⟮p⟯ →ₐ[F] Resid V := { j with commutes' := fun _ => rfl }
  have hv : Transcendental F (f a) := by
    intro hn
    exact hp (((isAlgebraic_algHom_iff f f.injective).mp hn).algHom F⟮p⟯.val)
  exact ⟨V,r ∘ t,f a,inferInstance,fun i => hj (algebraMap F F⟮p⟯ (t i)),hj a,
    hz,moving_limit ht hv⟩

end Septic
