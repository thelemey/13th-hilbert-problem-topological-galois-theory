import Septic.NinetyHodgeStandard

/-! Записка 52. §4. Вложения из внешней степени mathlib через миноры трёх векторов. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

abbrev Exterior (k : Type) [Field k] := ⋀[k]^3 (standard k)

noncomputable def minorAt (a b c : Label) : Exterior k →ₗ[k] k :=
  alternatingMapLinearEquiv
    (Matrix.detRowAlternating.compLinearMap
      ((LinearMap.pi fun i : Fin 3 => LinearMap.proj (![a,b,c] i)).comp
        (standard k).subtype))

noncomputable def components (k : Type) [Field k] : Exterior k →ₗ[k] Tensor k :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c => minorAt a b c

theorem components_pure (v : Fin 3 → standard k) (a b c : Label) :
    components k (ιMulti k 3 v) a b c =
      (Matrix.of fun i j : Fin 3 => (v i).val (![a,b,c] j)).det := by
  change minorAt a b c (ιMulti k 3 v) = _
  rw [minorAt,alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem components_alt (v : Fin 3 → standard k) :
    Alt (components k (ιMulti k 3 v)) := by
  constructor <;> intro a b c <;>
    simp [components_pure,Matrix.det_fin_three] <;> ring

theorem components_sum (v : Fin 3 → standard k) (a b : Label) :
    ∑ c, components k (ιMulti k 3 v) a b c = 0 := by
  have hh (i : Fin 3) : ∑ c, (v i).val c = 0 := (v i).property
  have hz (c : Label) :
      components k (ιMulti k 3 v) a b c =
        ((v 0).val a * (v 1).val b - (v 0).val b * (v 1).val a) * (v 2).val c +
        ((v 0).val b * (v 2).val a - (v 0).val a * (v 2).val b) * (v 1).val c +
        ((v 1).val a * (v 2).val b - (v 1).val b * (v 2).val a) * (v 0).val c := by
    simp [components_pure,Matrix.det_fin_three]
    ring
  simp only [hz,sum_add_distrib,← mul_sum,hh,mul_zero,add_zero]

theorem components_mem (w : Exterior k) : components k w ∈ cube k := by
  have ht : w ∈ Submodule.span k (Set.range (ιMulti k 3 (M:=standard k))) := by
    rw [ιMulti_span]; trivial
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    exact ⟨components_alt v,components_sum v⟩
  | zero => rw [map_zero]; exact (cube k).zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact (cube k).add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact (cube k).smul_mem a hx

noncomputable def embed (k : Type) [Field k] : Exterior k →ₗ[k] cube k :=
  (components k).codRestrict _ components_mem

end Hodge

end Septic.Ninety
