import Septic.FrobeniusGroup
import Septic.FrobeniusReduction
import Septic.NinetyFixStage

/-! Записка 54. §3. Поле всех семи остатков над полем общего значения имеет группу A₇ и степень 2520. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {x a b s : R} {z : Label → R}
open Equiv IntermediateField Module
open scoped IntermediateField
variable {k : Type} [Field k] [CharP k 17] [IsAlgClosed k] [Algebra k R]
variable {τ : A7 →* (R ≃ₐ[k] R)}
    (he : ∀ g i, τ g (z i) = z (g • i)) (hp : sevenPolynomial z = poly 14 s)
    (hi : Function.Injective z)

include he hp

omit [CharP k 17] [CharP R 17] [IsAlgClosed k] in
theorem preserve_value (g : A7) : τ g s = s := by
  have hh : sevenPolynomial z = poly (algebraMap k R 14) s := by rw [map_ofNat,hp]
  have hu := congrArg (τ g) (Ninety.root hh 0)
  rw [← hu]
  simpa only [Ninety.f,map_mul,map_sub,map_pow,map_one,AlgEquiv.commutes,he] using
    Ninety.root hh (g • (0:Label))

omit [CharP k 17] [CharP R 17] [IsAlgClosed k] in
theorem value_automorphisms (g : A7) :
    ∃ σ : R ≃ₐ[k⟮s⟯] R, ∀ i, σ (z i) = z (g • i) := by
  have ht (a : k⟮s⟯) : τ g (algebraMap k⟮s⟯ R a) = algebraMap k⟮s⟯ R a :=
    tensor_eq_on_adjoin (τ g).toRingEquiv.toRingHom (RingHom.id R) (fun b => (τ g).commutes b)
      (by rintro _ rfl; exact preserve_value he hp g) a
  exact ⟨AlgEquiv.ofRingEquiv (f:=(τ g).toRingEquiv) ht,he g⟩

include hi

set_option maxHeartbeats 750000 in
theorem cover :
    let K := k⟮s⟯
    let Y := labelField K z
    IsGalois K Y ∧ finrank K Y = 2520 ∧
      ∃ π : A7 ≃* (Y ≃ₐ[K] Y), ∀ g i, π g (labelIn K z i) = labelIn K z (g • i) := by
  intro K Y
  let t : K := ⟨s,mem_adjoin_simple_self k s⟩
  have hh : sevenPolynomial z = poly 14 (algebraMap K R t) := hp
  exact full_splitting k hh hi (value_automorphisms he hp)

end Septic.Frobenius
