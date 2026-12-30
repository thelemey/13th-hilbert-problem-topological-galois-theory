import Septic.TorusModel
import Septic.TorusModelShift

/-! Записка 57. §3. Спуск с действием группы. Над Ω действие на расщеплённой алгебре задаётся сдвигами. -/
namespace Septic.Torus
open Finset Module
open scoped Classical TensorProduct
variable {B C Ω : Type} [Field B] [Field C] [Field Ω] [Algebra B C] [Algebra B Ω]
    [Algebra C Ω] [IsScalarTower B C Ω] {ι : Type} [Fintype ι] {n : ℕ}
variable {y w : Fin n → Ω}

open Polynomial

/-- На модели задано действие (ℤ/2)ⁿ. После расщепления над Ω оно действует
регулярно. Изоморфизм над C сохраняет заданную нумерацию геометрических точек. -/
def SignedDescent (B : Type) [Field B] [Algebra B C] [Algebra B Ω] [IsScalarTower B C Ω]
    {p : Polynomial C} (y : Fin n → Ω) (hp : p.map (algebraMap C Ω) = poly y) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R) (_ : Module.Finite B R)
    (ρ : Signs n →* (R ≃ₐ[B] R)) (s : Ω ⊗[B] R ≃ₐ[Ω] (Bits n → Ω))
    (e : C ⊗[B] R ≃ₐ[C] AdjoinRoot p),
    (∀ b a i, s ((1:Ω) ⊗ₜ[B] ρ b a) i = s ((1:Ω) ⊗ₜ[B] a) (i+b.toAdd)) ∧
    ∀ c a i, sample (z:=wave y) hp (e (c ⊗ₜ[B] a)) i = algebraMap C Ω c * s ((1:Ω) ⊗ₜ[B] a) i

theorem signed_descent [CharZero Ω] (hh : ∀ i, ∃ a : B, w i ^ 2 = algebraMap B Ω a)
    (hn : ∀ i, w i ≠ 0) (c : Fin n → C) (hc : ∀ i, algebraMap C Ω (c i) * w i = y i)
    {p : Polynomial C} (hp : p.map (algebraMap C Ω) = poly y) (hi : Function.Injective (wave y)) :
    SignedDescent B y hp := by
  let R := model B w
  let s := AlgEquiv.ofBijective (combine Ω R) (model_split hh hn)
  obtain ⟨e,he⟩ := model_equivalence hh c hc hp hi
  have hs (a : R) (i : Bits n) : s ((1:Ω) ⊗ₜ[B] a) i = a.val i := by
    change combine Ω R ((1:Ω) ⊗ₜ[B] a) i = _
    rw [combine_tmul,map_one,one_mul]
  refine ⟨R,inferInstance,inferInstance,(model_size hh).1,modelAction B w,s,e,?_,?_⟩
  · intro b a i
    rw [hs,hs]
    exact model_action b a i
  intro t a i
  rw [he,hs,combine_tmul]

end Septic.Torus
