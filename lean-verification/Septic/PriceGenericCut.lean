import Septic.PriceSpecializeCut

/-! Записка 58. §4. Замена Чирнгаузена над произвольным бесконечным подполем характеристики нуль. -/
namespace Septic.Price
open Cost Torus Torus.Ultra Filter IntermediateField Descent
open scoped Classical Septic.Torus.Ultra Nat
variable {k M : Type} [Field k] [Field M] [Algebra k M] {K E : IntermediateField k M}
    {m n r : ℕ} {x y : Fin n → M}

theorem family_transform {I : Type} (U : Ultrafilter I) (x : Fin n → M)
    (a : I → Fin n → M) :
    family U (fun i => transform x (a i)) =
      transform (algebraMap M (Ultra U M) ∘ x) (family U a) := by
  funext j
  simp only [family,transform,germ_sum,Function.comp_apply]
  rfl

theorem generic_cut [IsAlgClosed M] [CharZero k] [CharZero M]
    (K : IntermediateField k M) (hi : Function.Injective x)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hm : 0 < m) (hr : 2 ≤ r) :
    ∃ a : Fin n → M, (∀ i, a i ∈ K) ∧ GoodCut (transform x a) m := by
  obtain ⟨U,t,ht,hb⟩ := grid_basis (k:=k) M (Fin n)
  letI : IsAlgClosed (Ultra U M) := closed U
  choose v hv hk using fun j => power_repr U (hb K j)
  let a (i : Fin n → k) (j : Fin n) := v j i
  have ha : family U a = t := funext hv
  have hi' : AlgebraicIndependent M (family U (fun i => transform x (a i))) := by
    rw [family_transform,ha]
    exact transform_independent hi ht
  obtain ⟨i,hh⟩ := (eventual_good (good_independent hi' e hm hr)).exists
  exact ⟨a i,fun j => hk j i,hh⟩

end Septic.Price
