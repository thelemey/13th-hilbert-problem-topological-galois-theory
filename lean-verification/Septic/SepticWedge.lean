import Septic.DifferentialCriterion
import Septic.Jacobian
import Septic.TowerCriterion
import Mathlib.Tactic.FinCases

/-! Записка 39, §§4–5. Критерий для настоящих внешних степеней
модуля дифференциалов Кэлера и проверка для постоянных коэффициентов. -/

namespace Septic
open Polynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]

/-- Injective field maps preserve and reflect vanishing of the wedge. -/
theorem wedge_zero_map {N : Type} [Field N] [CharZero N] [Algebra k N]
    (φ : M →ₐ[k] N) {n : ℕ} (y : Fin n → M) :
    wedge k (φ ∘ y) = 0 ↔ wedge k y = 0 := by
  rw [wedge_zero_iff_dependent, wedge_zero_iff_dependent,
    φ.algebraicIndependent_iff φ.injective]

omit [CharZero M] in
theorem simple_of_direction (D : Derivation k M M) {a b c x : M}
    (hD : D a = 0 ∧ D b = 0 ∧ D c = 1) (hx : f a b c x = 0) :
    fx a b c x ≠ 0 := by
  have he := congrArg D hx
  simp only [f, map_add, D.leibniz, D.leibniz_pow, D.map_one_eq_zero, map_zero,
    smul_eq_mul, nsmul_eq_mul, hD.1, hD.2.1, hD.2.2] at he
  intro hs
  apply root_ne_zero hx
  unfold fx at hs
  linear_combination he - D x * hs

/-- No hypothesis about the existence of the derivations or simplicity
of the roots is necessary. Independence of a,b,c gives both. -/
theorem root_wedge {a b c x y z : M} (h : AlgebraicIndependent k ![a,b,c])
    (hx : f a b c x = 0) (hy : f a b c y = 0) (hz : f a b c z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    wedge k ![x,y,z] ≠ 0 := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  have h₀ : d 0 a = 1 ∧ d 0 b = 0 ∧ d 0 c = 0 := by
    simpa using And.intro (hd 0 0) (And.intro (hd 1 0) (hd 2 0))
  have h₁ : d 1 a = 0 ∧ d 1 b = 1 ∧ d 1 c = 0 := by
    simpa using And.intro (hd 0 1) (And.intro (hd 1 1) (hd 2 1))
  have h₂ : d 2 a = 0 ∧ d 2 b = 0 ∧ d 2 c = 1 := by
    simpa using And.intro (hd 0 2) (And.intro (hd 1 2) (hd 2 2))
  have hj := (jacobian (d 0) (d 1) (d 2) h₀ h₁ h₂ hx hy hz
    (simple_of_direction _ h₂ hx) (simple_of_direction _ h₂ hy)
    (simple_of_direction _ h₂ hz) hxy hxz hyz).2
  intro he
  have hd' := wedge_det d ![x,y,z]
  rw [he,map_zero] at hd'
  apply hj
  refine Eq.trans ?_ hd'.symm
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem constant_polynomial_wedge {n : ℕ} {t : Fin n → M}
    (h : wedge k t ≠ 0) {P : k[X]} (hp : 0 < P.natDegree) :
    wedge k (fun i => aeval (t i) P) ≠ 0 := by
  apply (wedge_ne_iff_independent k _).mpr
  exact ((wedge_ne_iff_independent k t).mp h).polynomial_aeval_of_transcendental
    (f := fun _ => P) (fun _ => P.transcendental hp.ne'
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))))

variable {K E : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)

/-- Coefficients in E are evaluated before differentiation over k.
The form lives in the common field M. -/
def VanishingTriple (E : IntermediateField k M) (x : Label → L) (u : Triple) : Prop :=
  ∃ P : Polynomial E, 0 < P.natDegree ∧ P.natDegree < 7 ∧
    wedge k ((fun i => aeval (x i : M) P) ∘ u) = 0

omit [IsGalois K L] in
theorem dependent_iff_vanishing (u : Triple) :
    DependentTriple E x u ↔ VanishingTriple E x u := by
  simp only [DependentTriple, VanishingTriple, wedge_zero_iff_dependent]

include hρ hx in
theorem stage_iff_wedge (h : K ≤ E) (hi : E ⊓ L.restrictScalars k = K) (u : Triple) :
    Drops k E (stageField L E) M ↔ VanishingTriple E x u :=
  (stage_criterion ρ x hρ hx h hi u).trans (dependent_iff_vanishing x u)

include hρ hx in
theorem tower_iff_wedge (u : Triple) :
    SolvableByTower K L ↔ ∃ E : IntermediateField k M, Tower K E ∧
      E ⊓ L.restrictScalars k = K ∧ VanishingTriple E x u := by
  rw [tower_iff_polynomial ρ x hρ hx u]
  simp only [dependent_iff_vanishing]

end Septic
