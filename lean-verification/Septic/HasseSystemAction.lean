import Septic.HasseLift
import Septic.FrobeniusSystem

/-! Записка 55. §3. Ограничение действия на чётные перестановки и считывание матрицы точных дифференциалов. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}
open KaehlerDifferential IntermediateField
open scoped KaehlerDifferential IntermediateField
variable [CharP M 17] [IsAlgClosed k] {t : M} {z : Label → M} (h : CurveField k M)
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M))

def fullAction : Perm Label →* (M ≃ₐ[k] M) where
  toFun g := (σ g).restrictScalars k
  map_one' := by rw [map_one];rfl
  map_mul' g u := by rw [map_mul];rfl

def evenAction (ρ : Perm Label →* (M ≃ₐ[k] M)) : A7 →* (M ≃ₐ[k] M) :=
  ρ.comp (alternatingGroup Label).subtype

omit [CharP M 17] [IsAlgClosed k] in
theorem full_fixes (g : Perm Label) : fullAction σ g t = t := Ninety.fixes (σ g)

variable {ω : Label → Label → Ω[M⁄k]}

noncomputable def coefficients (d : Derivation k M M) (ω : Label → Label → Ω[M⁄k]) (i j : Label) :=
  d.liftKaehlerDifferential (ω i j)

omit [CharP M 17] [IsAlgClosed k] in
theorem system_coefficients (d : Derivation k M M) (hs : System (evenAction ρ) ω) :
    Frobenius.Balanced (coefficients d ω) ∧ InKernel d (coefficients d ω) := by
  refine ⟨⟨fun i j => ?_,fun i => ?_⟩,fun i j => ⟨ω i j,
    kernel_mem.mpr ⟨hs.regular i j,hs.exactForm i j⟩,rfl⟩⟩
  · rw [coefficients,hs.skew,map_neg,coefficients]
  simp only [coefficients,← map_sum,← add_sum_erase univ (fun j => ω i j) (mem_univ i),
    hs.diag,hs.rows,add_zero,map_zero]

include h
theorem system_even (hn : t ∉ pBase k M) (hd : d t = t)
    (hs : System (evenAction (fullAction σ)) ω) (g : A7) (i j : Label) :
    fullAction σ g.val (coefficients d ω i j) = coefficients d ω (g • i) (g • j) := by
  rw [coefficients,← action_evaluate h hn hd _ (full_fixes σ g.val)]
  exact congrArg d.liftKaehlerDifferential (hs.equiv g i j)

theorem coefficients_zero (hn : t ∉ pBase k M) (hd : d t = t)
    (hz : coefficients d ω = 0) : ω = 0 := by
  funext i j
  apply evaluate_injective h hn hd
  rw [Pi.zero_apply,Pi.zero_apply,map_zero]
  exact congrFun (congrFun hz i) j

end Septic.HasseWitt
