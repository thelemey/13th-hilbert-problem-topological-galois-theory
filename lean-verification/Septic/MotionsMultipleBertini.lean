import Septic.MotionsMultipleInclusion

/-! Записка 61. §6. Целостность тензорного квадрата и относительная алгебраическая замкнутость поля одновременных сечений. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K] [Finite I]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}

private theorem intercept_fraction {A R : Type} [CommRing A] [CommRing R] {j : A →+* R}
    {a b c d s : R} {x y u v : A} (ha : j x = a) (hb : j y = b)
    (hc : j u = c) (hd : j v = d)
    (hne : b-d ∈ nonZeroDivisors R) (h : a+s*b = c+s*d) : RegularFraction j s := by
  refine ⟨u-x,y-v,by rw [map_sub,hb,hd];exact hne,?_⟩
  rw [map_sub,map_sub,ha,hb,hc,hd]
  linear_combination h

omit [Finite I] in
private theorem rational_side {A R : Type} [CommRing A] [CommRing R] {j : A →+* R}
    (l : M →+* R) (a : E → A) (hl : ∀ b, j (a b) = l (algebraMap E M b))
    (ht : ∀ i, RegularFraction j (l (t i))) (hm : adjoin E (Set.range t) = ⊤) (x : M) : RegularFraction j (l x) := by
  apply rational_fractions l _ _ hm x
  · intro b
    rw [← hl b]
    exact .image j _
  · rintro _ ⟨i,rfl⟩
    exact ht i

private theorem regular_tensor_sides {A B : Type} [CommRing A] [IsDomain A]
    [Field B] [Algebra B M] {j : A →+* M ⊗[B] M} (hj : Function.Injective j)
    (pl : ∀ a : M, RegularFraction j (a ⊗ₜ[B] (1 : M)))
    (pr : ∀ a : M, RegularFraction j ((1 : M) ⊗ₜ[B] a)) : IsDomain (M ⊗[B] M) := by
  apply RegularFraction.domain hj
  intro z
  induction z with
  | zero => simpa only [map_zero] using RegularFraction.image j 0
  | tmul a b =>
    have hh := (pl a).mul (pr b)
    rwa [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hh
  | add a b ha hb => exact ha.add hb


set_option maxHeartbeats 850000 in
theorem multiple_domain [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates f g))
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤) :
    IsDomain (M ⊗[parameterField F t f g] M) := by
  let D := parameterField F t f g
  let R := M ⊗[D] M
  let l : M →ₐ[D] R := Algebra.TensorProduct.includeLeft
  let r : M →ₐ[D] R := Algebra.TensorProduct.includeRight
  have he {x : M} (h : x ∈ D) : l x = r x :=
    (l.commutes (⟨x,h⟩ : D)).trans (r.commutes _).symm
  have h₁ (i : I) : l (t i) = r (t i) :=
    he (subset_adjoin F _ (Set.mem_range_self (Sum.inl i)))
  obtain ⟨j,hj,hj'⟩ := multiple_inclusion hi ht hm
  let u := algebraMap E M
  have hl (a : E) : j (a ⊗ₜ[F] (1 : E)) = l (u a) := by rw [hj',map_one]; rfl
  have hr (a : E) : j ((1 : E) ⊗ₜ[F] a) = r (u a) := by rw [hj',map_one]; rfl
  have hne : l (u g) - r (u g) ∈ nonZeroDivisors R :=
    tensor_difference (multiple_parameters hi ht).2
  have h₂ (i : I) : RegularFraction j (l (t i)) := by
    have hc : l (intercepts t f g i) = r (intercepts t f g i) :=
      he (subset_adjoin F _ (Set.mem_range_self (Sum.inr i)))
    rw [intercepts,intercept,map_add,map_add,map_mul,map_mul,← h₁] at hc
    exact intercept_fraction (j:=j) (s:=l (t i)) (hl (f i)) (hl g) (hr (f i)) (hr g) hne hc
  have h₃ (i : I) : RegularFraction j (r (t i)) := by rw [← h₁];exact h₂ i
  exact regular_tensor_sides (B:=D) (j:=j) hj
    (rational_side (t:=t) (j:=j) l.toRingHom (fun a => a ⊗ₜ[F] (1:E)) hl h₂ hm)
    (rational_side (t:=t) (j:=j) r.toRingHom (fun a => (1:E) ⊗ₜ[F] a) hr h₃ hm)

theorem multiple_bertini [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates f g))
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤) :
    algebraicClosure (parameterField F t f g) M = ⊥ := by
  letI := multiple_domain hi ht hm
  exact closed_of_tensor_domain

end Septic.Motions
