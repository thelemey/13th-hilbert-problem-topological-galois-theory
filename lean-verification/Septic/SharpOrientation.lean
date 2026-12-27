import Septic.SharpField

/-! Записка 41, §12. При присоединении ориентации степень
возрастает не более чем вдвое. Множитель 3 поэтому сохраняется. -/
namespace Septic.Sharp
open Polynomial Module IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [CharZero Ω] [IsAlgClosed Ω] {a b c z : Ω} {x : Label → Ω}

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem orientation_eq (k : Type) [Field k] [Algebra k Ω] (a b c : Ω) (x : Label → Ω) :
    extendScalars (coeff_le_oriented k a b c x) = (coeffField k a b c)⟮delta x⟯ := by
  apply restrictScalars_injective k
  rw [extendScalars_restrictScalars,restrictScalars_adjoin_eq_sup,sup_comm]
  unfold coeffField orientedBase
  rw [← adjoin_union,Set.singleton_union]

theorem orientation_degree (k : Type) [Field k] [Algebra k Ω] (hx : RootLabels a b c x) :
    let n := finrank (coeffField k a b c) (extendScalars (coeff_le_oriented k a b c x))
    0 < n ∧ n ≤ 2 := by
  rw [orientation_eq]
  let K := coeffField k a b c
  let d : K := ⟨rootDiscriminant x,disc_mem k hx⟩
  let P := X^2 - C d
  have hm : P.Monic := monic_X_pow_sub_C d (by decide)
  have he : aeval (delta x) P = 0 := by
    simp only [P,map_sub,map_pow,aeval_X,aeval_C,delta_sq]
    exact sub_self _
  have hi : IsIntegral K (delta x) := ⟨P,hm,he⟩
  change 0 < finrank K K⟮delta x⟯ ∧ finrank K K⟮delta x⟯ ≤ 2
  rw [IntermediateField.adjoin.finrank hi]
  exact ⟨minpoly.natDegree_pos hi,(natDegree_le_of_dvd (minpoly.dvd K _ he) hm.ne_zero).trans
    (by unfold P; compute_degree!)⟩

theorem oriented_dvd [CharZero k] (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (i : Label) {F : IntermediateField (orientedBase k a b c x) Ω}
    (hd : (minpoly F (x i)).natDegree = 7)
    (h₁ : RationalImage F (x i) z) (h₂ : RationalImage F (exampleValue (x i)) z) :
    3 ∣ finrank (orientedBase k a b c x) F := by
  let K := coeffField k a b c
  let B := orientedBase k a b c x
  letI : Algebra K B := (inclusion (coeff_le_oriented k a b c x)).toAlgebra
  letI : Algebra K F := ((algebraMap B F).comp (algebraMap K B)).toAlgebra
  letI : IsScalarTower K B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hb : 0 < finrank K B ∧ finrank K B ≤ 2 := orientation_degree k hx
  have ht : 3 ∣ finrank K F := coeff_dvd h (hx.roots i) hd h₁ h₂
  rw [← finrank_mul_finrank K B F] at ht
  exact (Nat.prime_three.dvd_mul.mp ht).resolve_left (by omega)

end Septic.Sharp
