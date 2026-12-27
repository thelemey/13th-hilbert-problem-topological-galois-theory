import Septic.TwoExternal

/-! Записка 43, §7. Направление на алгебраическом надполе
определяется значениями на образе D и на двух внешних аргументах. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {F k M Ω : Type} [Field F] [Field k] [Field M] [Field Ω]
    [Algebra F M] [Algebra M Ω] [Algebra k Ω]

theorem kills_mapped_adjoin (d : Derivation k Ω Ω) (z : M)
    (hf : ∀ x : F, d (algebraMap M Ω (algebraMap F M x)) = 0)
    (hz : d (algebraMap M Ω z) = 0) :
    ∀ a : F⟮z⟯, d (algebraMap M Ω (a : M)) = 0 := by
  intro a
  refine adjoin_induction F (p := fun y _ => d (algebraMap M Ω y) = 0)
    ?_ hf ?_ ?_ ?_ a.property
  · rintro _ rfl; exact hz
  · intro x y _ _ hx hy
    rw [map_add,map_add,hx,hy,add_zero]
  · intro x _ hx
    rw [map_inv₀,d.leibniz_inv,hx,smul_zero]
  · intro x y _ _ hx hy
    rw [map_mul,d.leibniz,hx,hy,smul_zero,smul_zero,add_zero]

theorem mapped_algebraic_zero [CharZero F] [Algebra.IsAlgebraic F M]
    [Algebra.IsAlgebraic M Ω] (d : Derivation k Ω Ω)
    (hf : ∀ x : F, d (algebraMap M Ω (algebraMap F M x)) = 0) : d = 0 := by
  letI : Algebra F Ω := ((algebraMap M Ω).comp (algebraMap F M)).toAlgebra
  letI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := Algebra.IsAlgebraic.trans F M Ω
  exact Derivation.ext fun z => kills_algebraic (E := F) d hf (Algebra.IsAlgebraic.isAlgebraic z)

variable [Algebra k M] [CharZero k] [Algebra.IsAlgebraic M Ω] {D : IntermediateField k M}
    {p q : M}

theorem external_mapped_zero (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    (d : Derivation k Ω Ω) (hz : ∀ a ∈ D, d (algebraMap M Ω a) = 0)
    (h₁ : d (algebraMap M Ω p) = 0) (h₂ : d (algebraMap M Ω q) = 0) : d = 0 := by
  letI := external_algebraic hd hm hp hq
  have ha := kills_mapped_adjoin (F := D) d p (fun x => hz x x.property) h₁
  have hb := kills_mapped_adjoin (F := D⟮p⟯) d q ha h₂
  exact mapped_algebraic_zero (F := D⟮p⟯⟮q⟯) (M := M) d hb

end Septic
