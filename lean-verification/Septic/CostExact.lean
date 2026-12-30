import Septic.CostAttained

/-! Записка 60. §3. Точная стоимость абелева торсора в произвольной размерности. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ} [∀ i, NeZero (m i)]
    {E : IntermediateField k P}

variable [CharZero k] [CharZero P] [IsAlgClosed k]
    (e : A ≃* Cycles m) (hm : ∀ i j, i ≤ j → m j ∣ m i)
    {r : ℕ} {x : Fin r → P} (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective τ) (h : LinearAction τ x)

include e hm hi ht hu h

omit [CharZero P] in
theorem abelian_lower {Ω : Type} [Field Ω] [Algebra k Ω] [CharZero Ω]
    {j : P →ₐ[k] Ω} {L : IntermediateField k Ω} (he : base τ j ≤ L)
    (hp : 0 < extensionDegree (base τ j) L) (hd : FullDescent τ j he d) :
    tailOrder m d ∣ extensionDegree (base τ j) L := by
  rw [← invariant_gcd e hm]
  exact (theorem_two hi ht hu h (φ:=MonoidHom.id A) (fun _ _ h => h) he hp hd).2

theorem abelian_exact (d : ℕ) :
    let K := base τ (AlgHom.id k P)
    IsLeast {q | ∃ (E : IntermediateField k P) (he : K ≤ E), 0 < q ∧
        extensionDegree K E = q ∧ Equivariant τ he d} (tailOrder m d) ∧
    IsLeast {q | ∃ (E : IntermediateField k P) (he : K ≤ E), 0 < q ∧
        extensionDegree K E = q ∧ FullDescent τ (AlgHom.id k P) he d} (tailOrder m d) := by
  intro K
  obtain ⟨E,he,hq,hd⟩ := attained e hu d
  refine ⟨⟨⟨E,he,tail_positive _ _,hq,hd⟩,?_⟩,⟨⟨E,he,tail_positive _ _,hq,hd.forget⟩,?_⟩⟩
  · rintro _ ⟨F,hF,hp,rfl,hM⟩
    exact Nat.le_of_dvd hp (abelian_lower e hm hi ht hu h hF hp hM.forget)
  rintro _ ⟨F,hF,hp,rfl,hM⟩
  exact Nat.le_of_dvd hp (abelian_lower e hm hi ht hu h hF hp hM)

end Septic.Cost
