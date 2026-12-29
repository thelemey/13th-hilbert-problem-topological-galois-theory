import Septic.MonodromyLift
import Septic.MonodromyStabilizerForm
import Septic.MonodromyFields
import Septic.MonodromyPrice

/-! Записка 53. §§3–7. Сравнение на относительных формах и два определения поля спуска. -/
namespace Septic.Monodromy
attribute [local instance 2000] Semiring.toModule
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
variable {ρ σ} {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}
    {d : Derivation k C C} {δ : Derivation k E E} {z : E} {J : Subgroup Γ}
variable {H V : Type} [Group H] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {φ : Γ →* H} {T : H →* (V ≃ₗ[k] V)}
open Module KaehlerDifferential
open scoped KaehlerDifferential
variable {N : IntermediateField k X} {n : ℕ} {Y : Type} [Field Y] [Algebra k Y]
    {τ : Γ →* (Y ≃ₐ[k] Y)} {j : Y →ₐ[k] X} {U : Submodule k V}

def Realizes (N : IntermediateField k X) (σ : Γ →* (X ≃ₐ[k] X))
    (π : A7 ≃* (C ≃ₐ[E] C)) (d : Derivation k C C) (z : E)
    (φ : Γ →* H) (T : H →* (V ≃ₗ[k] V)) (U : Submodule k V) : Prop :=
  ∀ r : Γ, ModelsPair N T (φ r) C.val ((σ r).toAlgHom.comp C.val) π d z U

variable [CharZero k] [CharZero X] [IsAlgClosed k] [IsGalois E C]
    (h : FaithfulCurve ρ C) (ha : Adapted d δ z)
    (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    (hc : ∀ g t x, ρ g (σ t x) = σ t (ρ g x))
    (hr : algebraicClosure N X = ⊥) (hn : Algebra.trdeg k N = n)
    (hf : ∀ g a, a ∈ N → ρ g a = a)
    (ht : Realizes N σ π d z φ T U)

include h ha hp hc hr hn hf ht

omit [Finite Γ] [FiniteDimensional k V] [IsAlgClosed k] [IsGalois E C] in
theorem Realizes.compares : Compares σ π d z φ T := by
  intro r
  have hu (g) (a : C) : ρ g (C.val a) = C.val (π g a) := (hp g a).symm
  let v := (σ r).toAlgHom.comp C.val
  have hv (g) (a : C) : ρ g (v a) = v (π g a) :=
    (hc g r a.val).trans (congrArg (σ r) (hp g a).symm)
  exact ModelsPair.comparison h.curve ha hu hv hr hn hf (ht r)

omit [Finite Γ] [FiniteDimensional k V] in
theorem Realizes.stabilizer : (fixes_image T U.subtype).comap φ = fixes σ C := by
  ext r
  have hu (g) (a : C) : ρ g (C.val a) = C.val (π g a) := (hp g a).symm
  let v := (σ r).toAlgHom.comp C.val
  have hv (g) (a : C) : ρ g (v a) = v (π g a) :=
    (hc g r a.val).trans (congrArg (σ r) (hp g a).symm)
  exact (ModelsPair.detect h.curve ha hu hv hr hn hf (ht r)).trans
    ⟨fun ht x hx => (DFunLike.congr_fun ht (⟨x,hx⟩ : C)).symm,
      fun hh => AlgHom.ext (fun x => (show σ r x.val = x.val from hh _ x.property).symm)⟩

omit [FiniteDimensional k V] in
theorem Realizes.fields (hj : C ≤ below σ J)
    (hi : Function.Injective τ) (he : ∀ g y, σ g (j y) = j (τ g y)) :
    let R := below τ ((fixes_image T U.subtype).comap φ)
    R = below τ (fixes σ C) ∧ R ≤ below τ J ⊓ below τ φ.ker ∧ C ≤ below σ ⊤ ⊔ R.map j := by
  intro R
  have hh : R = below τ (fixes σ C) := congrArg (below τ)
    (Realizes.stabilizer h ha hp hc hr hn hf ht)
  refine ⟨hh,le_inf ?_ (below_anti τ (ker_fixes φ U.subtype)),?_⟩
  · rw [hh]
    exact below_anti τ ((le_below σ).mp hj)
  · rw [hh,← composite hi he]
    exact (le_below σ).mpr le_rfl

end Septic.Monodromy
