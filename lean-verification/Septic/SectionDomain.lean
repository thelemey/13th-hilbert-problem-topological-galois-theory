import Septic.SectionFree

/-! Записка 44, §9. Тензорный квадрат поля функций над полем
общего сечения цел. Выражаем наклон через две точки и пользуемся
регулярностью разности вторых координат. -/
namespace Septic
open IntermediateField
open scoped IntermediateField TensorProduct
variable {F E M : Type} [Field F] [Field E] [Field M]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : M} {f g : E}

private theorem intercept_fraction {A R : Type} [CommRing A] [CommRing R] {j : A →+* R}
    {a b c d s : R} {x y u v : A} (ha : j x = a) (hb : j y = b)
    (hc : j u = c) (hd : j v = d)
    (hne : b-d ∈ nonZeroDivisors R) (h : a+s*b = c+s*d) : RegularFraction j s := by
  refine ⟨u-x,y-v,by rw [map_sub,hb,hd];exact hne,?_⟩
  rw [map_sub,map_sub,ha,hb,hc,hd]
  linear_combination h

private theorem rational_side {A R : Type} [CommRing A] [CommRing R] {j : A →+* R}
    (l : M →+* R) (a : E → A) (hl : ∀ b, j (a b) = l (algebraMap E M b))
    (ht : RegularFraction j (l t)) (hm : E⟮t⟯ = ⊤) (x : M) : RegularFraction j (l x) := by
  apply rational_fractions l _ _ hm x
  · intro b
    rw [← hl b]
    exact .image j _
  · rintro _ rfl
    exact ht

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

private theorem rational_domain {A R : Type} [CommRing A] [CommRing R]
    (j : A →+* R) (l r : M →+* R)
    (a b : E → A) (hl : ∀ x, j (a x) = l (algebraMap E M x))
    (hr : ∀ x, j (b x) = r (algebraMap E M x)) (h₁ : l t = r t)
    (h₂ : l (algebraMap E M f)+l t*l (algebraMap E M g) =
      r (algebraMap E M f)+l t*r (algebraMap E M g))
    (hne : l (algebraMap E M g)-r (algebraMap E M g) ∈ nonZeroDivisors R)
    (hm : E⟮t⟯ = ⊤)
    (h : (∀ x, RegularFraction j (l x)) → (∀ x, RegularFraction j (r x)) → IsDomain R) :
    IsDomain R := by
  have h₃ := intercept_fraction (hl f) (hl g) (hr f) (hr g) hne h₂
  have h₄ : RegularFraction j (r t) := by rw [← h₁]; exact h₃
  exact h (rational_side l a hl h₃ hm) (rational_side r b hr h₄ hm)

theorem section_domain [IsAlgClosed F] (hi : AlgebraicIndependent F ![f,g])
    (ht : Transcendental E t) (hm : E⟮t⟯ = ⊤) :
    IsDomain (M ⊗[sectionField F t f g] M) := by
  let D := sectionField F t f g
  let R := M ⊗[D] M
  let l : M →ₐ[D] R := Algebra.TensorProduct.includeLeft
  let r : M →ₐ[D] R := Algebra.TensorProduct.includeRight
  have he {x : M} (h : x ∈ D) : l x = r x :=
    (l.commutes (⟨x,h⟩ : D)).trans (r.commutes _).symm
  have h₁ := he (show t ∈ D from subset_adjoin F _ (Set.mem_insert _ _))
  have h₂ := he (show intercept t f g ∈ D from subset_adjoin F _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [intercept,map_add,map_add,map_mul,map_mul,← h₁] at h₂
  letI : IsDomain (E ⊗[F] E) := integral_product F E E
  obtain ⟨j,hj,hj'⟩ := section_inclusion hi ht hm
  let u := algebraMap E M
  have hl (a : E) : j (a ⊗ₜ[F] (1 : E)) = l (u a) := by rw [hj',map_one]; rfl
  have hr (a : E) : j ((1 : E) ⊗ₜ[F] a) = r (u a) := by rw [hj',map_one]; rfl
  have hne : l (u g) - r (u g) ∈ nonZeroDivisors R := tensor_difference (section_free hi ht)
  exact rational_domain (f := f) (g := g) (t := t) j l.toRingHom r.toRingHom
    (fun a => a ⊗ₜ[F] (1 : E)) (fun a => (1 : E) ⊗ₜ[F] a)
    hl hr h₁ h₂ hne hm (regular_tensor_sides (B := D) (j := j) hj)

end Septic
