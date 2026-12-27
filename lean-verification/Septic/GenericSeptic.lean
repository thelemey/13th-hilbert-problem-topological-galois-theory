import Septic.SepticCriterion
import Mathlib.RingTheory.Localization.Integral

/-! Записки 39 и 42. Начальные данные в алгебраическом замыкании
поля рациональных функций от трёх формальных переменных. -/
namespace Septic.Generic

variable (k : Type) [Field k]

abbrev R := MvPolynomial (Fin 3) k
abbrev F := FractionRing (R k)
abbrev Closure := AlgebraicClosure (F k)

noncomputable def parameter (i : Fin 3) : Closure k :=
  algebraMap (F k) (Closure k) (algebraMap (R k) (F k) (MvPolynomial.X i))

theorem independent : AlgebraicIndependent k ![parameter k 0,parameter k 1,parameter k 2] := by
  have he : ![parameter k 0,parameter k 1,parameter k 2] = parameter k := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  have hi := (MvPolynomial.algebraicIndependent_X (Fin 3) k).map'
    (f := IsScalarTower.toAlgHom k (R k) (F k)) (IsFractionRing.injective _ _)
  exact hi.map' (f := IsScalarTower.toAlgHom k (F k) (Closure k))
    (algebraMap (F k) (Closure k)).injective

theorem dimension : Algebra.trdeg k (Closure k) = 3 := by
  letI : Algebra.IsAlgebraic (R k) (F k) :=
    (IsFractionRing.isAlgebraic_iff' (R k) (R k) (F k)).mp inferInstance
  letI : FaithfulSMul (F k) (Closure k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (F k) (Closure k)).injective
  rw [← trdeg_add_eq k (F k),trdeg_eq_zero (R := F k),add_zero,
    ← trdeg_add_eq k (R k),trdeg_eq_zero (R := R k),add_zero]
  simp [R,MvPolynomial.trdeg_of_isDomain]

variable [CharZero k]

/-- The only input is the ground field of characteristic zero. -/
theorem model :
    let a := parameter k 0
    let b := parameter k 1
    let c := parameter k 2
    ∃ x : Label → Closure k, RootLabels a b c x ∧
      let K := orientedBase k a b c x
      let L := septicField k a b c x
      FiniteDimensional K L ∧ IsGalois K L ∧
      (∃ ρ : A7 ≃* (L ≃ₐ[K] L), ∀ g i, ρ g (labelIn K x i) = labelIn K x (g • i)) ∧
      ∀ i u, Criteria K L (labelIn K x) i u := by
  intro a b c
  obtain ⟨x,hx⟩ := exists_labels (independent k)
  obtain ⟨hf,hg,hr⟩ := septic_group (independent k) hx (dimension k)
  exact ⟨x,hx,hf,hg,hr,septic_criteria (independent k) hx (dimension k)⟩

end Septic.Generic
