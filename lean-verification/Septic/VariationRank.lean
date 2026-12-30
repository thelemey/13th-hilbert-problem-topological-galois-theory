import Septic.VariationFamily
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Записка 61, §6. Дифференциал в карте P=X. Входные вариации имеют
нулевые свободный и линейный члены. На выходе берётся фактор по 1,x. -/
namespace Septic.Variation
open Polynomial Module
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M] {m n d : ℕ}
    {x : Fin n → M} {f : M[X]}

def affine (x : Fin n → M) : (M × M) →ₗ[M] (Fin n → M) where
  toFun p i := p.1*x i+p.2
  map_add' p q := by ext i; simp; ring
  map_smul' t p := by ext i; simp; ring

theorem affine_inj (hn : 2 ≤ n) (hi : Function.Injective x) :
    Function.Injective (affine x) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ h
  have he (i : Fin n) : a*x i+b = 0 := congrFun h i
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have ha : a = 0 := by
    have hh : a*(x i-x j) = 0 := by linear_combination he i - he j
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (hi.ne hij))
  have hb : b = 0 := by simpa [ha] using he i
  simp [ha,hb]

def slice (M : Type) [Field M] (d : ℕ) : Submodule M M[X] :=
  degreeLT M (d+1) ⊓ LinearMap.ker (lcoeff M 0) ⊓ LinearMap.ker (lcoeff M 1)

def raw (k : Type) [Field k] [Algebra k M] (x : Fin n → M) (d : ℕ) :
    (Derivation k M M × slice M d) →ₗ[M] (Fin n → M) where
  toFun v i := v.1 (x i) + eval (x i) v.2.val
  map_add' p q := by ext i; simp; ring
  map_smul' t p := by ext i; simp [eval_smul,mul_add]

def tangent (k : Type) [Field k] [Algebra k M] (x : Fin n → M) (d : ℕ) :
    (Derivation k M M × slice M d) →ₗ[M] ((Fin n → M) ⧸ LinearMap.range (affine x)) :=
  (LinearMap.range (affine x)).mkQ.comp (raw k x d)

theorem onto [CharZero M] (h : Motions.Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d) (hn : n ≤ m+d+1) :
    Function.Surjective (tangent k x d) := by
  intro z
  obtain ⟨y,rfl⟩ := (LinearMap.range (affine x)).mkQ_surjective z
  obtain ⟨D,P,a,b,hp,h₀,h₁,he⟩ := h.tangent_surjective hi hx hd hn y
  have hm : P ∈ slice M d :=
    ⟨⟨mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))),h₀⟩,h₁⟩
  refine ⟨(D,⟨P,hm⟩),?_⟩
  rw [tangent,LinearMap.comp_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨(a,b),?_⟩
  funext i
  change a*x i+b = D (x i)+eval (x i) P-y i
  rw [he i]
  ring

theorem rank [CharZero M] (h : Motions.Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d) (hn : n ≤ m+d+1) :
    finrank M (LinearMap.range (tangent k x d)) = n-2 := by
  have h₂ : 2 ≤ n := by have := h.pos; have := h.lt; omega
  have he := (LinearMap.range (affine x)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (affine_inj h₂ hi),finrank_prod,finrank_self,
    finrank_pi,Fintype.card_fin] at he
  rw [LinearMap.range_eq_top.mpr (onto h hi hx hd hn),finrank_top]
  omega

end
end Septic.Variation
