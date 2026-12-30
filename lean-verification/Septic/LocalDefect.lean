import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Записка 14, §8. Линейная алгебра на нормализации и ядре
умножения на параметр. Пространство V может иметь бесконечную
размерность, конечномерным предполагается только фактор по S.
Индексы ветвей — одна выделенная ветвь и n остальных. -/

namespace Septic.LocalDefect
open Module

variable {K V H Q : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup H] [Module K H] [AddCommGroup Q] [Module K Q] {n : ℕ}

noncomputable def differences (e : V →ₗ[K] (Option (Fin n) → K)) :
    V →ₗ[K] (Fin n → K) where
  toFun x := fun i => e x (some i) - e x none
  map_add' x y := by
    funext i
    simp only [map_add,Pi.add_apply]
    abel
  map_smul' c x := by
    funext i
    simp [smul_sub,mul_sub]

theorem branch_bound (S : Submodule K V) [FiniteDimensional K (V ⧸ S)]
    (e : V →ₗ[K] (Option (Fin n) → K)) (he : Function.Surjective e)
    (hs : ∀ x ∈ S, ∀ i, e x (some i) = e x none)
    (u : H →ₗ[K] (V ⧸ S)) (hu : Function.Injective u)
    (hc : ∀ y, ∃ x, u y = S.mkQ x ∧ ∀ i, e x (some i) = e x none) :
    finrank K H + n ≤ finrank K (V ⧸ S) := by
  let f := S.liftQ (differences e) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    exact sub_eq_zero.mpr (hs x hx i))
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨x,hx⟩ := he (fun z => z.elim 0 v)
    refine ⟨S.mkQ x,?_⟩
    funext i
    change e x (some i) - e x none = v i
    rw [hx]
    exact sub_zero _
  have hul (y) : u y ∈ LinearMap.ker f := by
    obtain ⟨x,hx,h⟩ := hc y
    rw [hx,LinearMap.mem_ker]
    funext i
    exact sub_eq_zero.mpr (h i)
  have hl := LinearMap.finrank_le_finrank_of_injective (f := u.codRestrict _ hul)
    (fun a b h => hu (congrArg Subtype.val h))
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_fin_fun] at hr
  omega

variable [FiniteDimensional K Q]

theorem torsion (T : Q →ₗ[K] Q) :
    finrank K (Q ⧸ LinearMap.range T) = finrank K (LinearMap.ker T) := by
  have ha := T.finrank_range_add_finrank_ker
  have hb := (LinearMap.range T).finrank_quotient_add_finrank
  omega

theorem genus_bound (S : Submodule K V) [FiniteDimensional K (V ⧸ S)]
    (e : V →ₗ[K] (Option (Fin n) → K)) (he : Function.Surjective e)
    (hs : ∀ x ∈ S, ∀ i, e x (some i) = e x none)
    (T : Q →ₗ[K] Q) (u : LinearMap.ker T →ₗ[K] (V ⧸ S)) (hu : Function.Injective u)
    (hc : ∀ y, ∃ x, u y = S.mkQ x ∧ ∀ i, e x (some i) = e x none)
    (r : (Q ⧸ LinearMap.range T) →ₗ[K] H) (hr : Function.Surjective r) :
    finrank K H + n ≤ finrank K (V ⧸ S) := by
  have hb := branch_bound S e he hs u hu hc
  have hd := r.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr,finrank_top,torsion] at hd
  omega

end Septic.LocalDefect
