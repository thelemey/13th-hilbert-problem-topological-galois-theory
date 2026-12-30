import Septic.HasseValuationFactor

/-! Записка 57. §2. Специализация, обнуляющая произвольную k-подалгебру без единицы, не содержащую единицу поля. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x y : Fin n → Ω} {a b : Ω}

def graph (I : Submodule k Ω) (h : ∀ a ∈ I, ∀ b ∈ I, a*b ∈ I) : Subring (Ω × k) where
  carrier := {u | u.1 - algebraMap k Ω u.2 ∈ I}
  zero_mem' := by change (0:Ω) - algebraMap k Ω 0 ∈ I;simp
  one_mem' := by change (1:Ω) - algebraMap k Ω 1 ∈ I;simp
  add_mem' := by
    rintro ⟨x,c⟩ ⟨y,d⟩ (hx : x - algebraMap k Ω c ∈ I) (hy : y - algebraMap k Ω d ∈ I)
    change x+y - algebraMap k Ω (c+d) ∈ I
    rw [map_add,add_sub_add_comm]
    exact I.add_mem hx hy
  neg_mem' := by
    rintro ⟨x,c⟩ (hx : x - algebraMap k Ω c ∈ I)
    change -x - algebraMap k Ω (-c) ∈ I
    rw [map_neg,neg_sub_neg,← neg_sub]
    exact I.neg_mem hx
  mul_mem' := by
    rintro ⟨x,c⟩ ⟨y,d⟩ (hx : x - algebraMap k Ω c ∈ I) (hy : y - algebraMap k Ω d ∈ I)
    change x*y - algebraMap k Ω (c*d) ∈ I
    have hh := I.add_mem (h _ hx _ hy) (I.add_mem (I.smul_mem d hx) (I.smul_mem c hy))
    rw [Algebra.smul_def,Algebra.smul_def] at hh
    rw [map_mul]
    convert hh using 1
    ring

theorem annihilate (I : Submodule k Ω) (hm : ∀ a ∈ I, ∀ b ∈ I, a*b ∈ I) (h : 1 ∉ I) :
    ∃ (V : ValuationSubring Ω) (j : k →+* Resid V),
      (∀ c : k, Reduces V (algebraMap k Ω c) (j c)) ∧ ∀ a ∈ I, Reduces V a 0 := by
  let R := graph I hm
  let p := (RingHom.fst Ω k).comp R.subtype
  let q := (RingHom.snd Ω k).comp R.subtype
  have hc (c : k) : (algebraMap k Ω c,c) ∈ R := by
    change algebraMap k Ω c - algebraMap k Ω c ∈ I
    simp
  have hp : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨a,c⟩,ha⟩ (he : a = 0)
    subst a
    change (0:Ω) - algebraMap k Ω c ∈ I at ha
    rw [zero_sub,I.neg_mem_iff] at ha
    have hz : c = 0 := by
      by_contra hn
      have hh := I.smul_mem c⁻¹ ha
      rw [Algebra.smul_def,← map_mul,inv_mul_cancel₀ hn,map_one] at hh
      exact h hh
    subst c
    rfl
  obtain ⟨V,j,_,hj⟩ := factor_place p hp q (fun c => ⟨⟨_,hc c⟩,rfl⟩)
  refine ⟨V,j,fun c => hj ⟨_,hc c⟩,fun a ha => ?_⟩
  have hu : (a,0) ∈ R := by change a - algebraMap k Ω 0 ∈ I;simpa
  rw [← map_zero j]
  exact hj ⟨_,hu⟩

end Septic.Torus
