import Septic.PriceLinearized
import Septic.PriceEquation
import Septic.PriceOrbit
import Septic.RestrictGalois

/-! Записка 58. §2. Лемма о линеаризации для полиномиального действия на координатах. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}
variable {G : Type} [Group G] {σ : G →* (M ≃ₐ[k] M)} {τ : G →* (U ≃ₐ[k] U)}
    {L : G → Fin n → MvPolynomial (Fin n) k}

theorem linearization [Finite G] [IsAlgClosed k] [CharZero M]
    [FiniteDimensional (adjoin k (Set.range x)) M]
    (hi : AlgebraicIndependent k x) (h : CurveField k U)
    (hc : Coordinates σ x L) (ht : Over σ τ) (hu : Function.Injective τ) :
    Bundle τ (finrank (adjoin k (Set.range x)) M) := by
  letI := Fintype.ofFinite G
  obtain ⟨p,hp,hq⟩ := equation hi h.trdeg
  obtain ⟨r,hr,hd,he⟩ := invariant_equation hc hi ht hp.ne_zero hq hu
  exact divisor_from_equation hi h hr hd he

variable {B : Type} [Field B] [Algebra k B] [Algebra B M] [IsScalarTower k B M]

def downstairs (k : Type) [Field k] [Algebra k M] [Algebra k B] [IsScalarTower k B M] :
    (M ≃ₐ[B] M) →* (M ≃ₐ[k] M) where
  toFun g := g.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl

theorem Component.bundle [FiniteDimensional B M] [IsAlgClosed k] [CharZero M]
    [FiniteDimensional (adjoin k (Set.range x)) M] (h : Component B U)
    (hi : AlgebraicIndependent k x)
    (hl : ∀ (g : M ≃ₐ[B] M) i, g (x i) ∈ Submodule.span k (Set.range x)) :
    ∃ τ : (M ≃ₐ[B] M) →* (U ≃ₐ[k] U), Function.Injective τ ∧
      Over (downstairs (M:=M) (B:=B) k) τ ∧ Bundle τ (finrank (adjoin k (Set.range x)) M) := by
  let τ := restricted (MonoidHom.id (M ≃ₐ[B] M)) U h.stable
  have ht : Over (downstairs (M:=M) (B:=B) k) τ := fun _ _ => rfl
  have hu : Function.Injective τ := by
    apply (injective_iff_map_eq_one _).mpr
    intro g hg
    apply h.faithful
    exact fun z hz => congrArg Subtype.val (DFunLike.congr_fun hg (⟨z,hz⟩ : U))
  obtain ⟨l,hc⟩ := coordinates (σ:=downstairs k (M:=M) (B:=B)) (x:=x) hl
  exact ⟨τ,hu,ht,linearization hi h.curve hc ht hu⟩

end Septic.Price
