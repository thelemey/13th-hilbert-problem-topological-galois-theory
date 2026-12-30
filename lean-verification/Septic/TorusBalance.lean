import Septic.TorusSparseSeven

/-! Записка 57. §4. Эквивариантное устранение масштаба для чётной группы на семи буквах. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

noncomputable def moment (x : Label → Ω) : Ω := ∑ i, x i ^ 2

noncomputable def balance (x : Label → Ω) (i : Label) : Ω :=
  moment x ^ 10 / delta x * x i

theorem delta_scale (c : Ω) (x : Label → Ω) :
    delta (fun i => c*x i) = c^21 * delta x := by
  have hh : (∑ i : Label, (Ioi i).card) = 21 := by decide
  simp only [delta,Matrix.det_vandermonde,← mul_sub,prod_mul_distrib,prod_const,
    prod_pow_eq_pow_sum,hh]

theorem balance_scale {c : Ω} (hc : c ≠ 0) (x : Label → Ω) :
    balance (fun i => c*x i) = balance x := by
  have hm : moment (fun i => c*x i) = c^2 * moment x := by
    simp only [moment,mul_pow,Finset.mul_sum]
  funext i
  rw [balance,balance,hm,delta_scale,mul_pow,← pow_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,← inv_pow]
  calc
    _ = (c^21 * c⁻¹^21) * (moment x ^ 10 * (delta x)⁻¹ * x i) := by ring
    _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hc,one_pow,one_mul]

theorem balance_mem (k : Type) [Field k] [Algebra k Ω] (x : Label → Ω) (i : Label) :
    balance x i ∈ generated k x := by
  let L := generated k x
  have hx (j) : x j ∈ L := (inside k x j).property
  have hm : moment x ∈ L := L.sum_mem fun j _ => pow_mem (hx j) _
  have hd : delta x ∈ L := by
    rw [delta,Matrix.det_vandermonde]
    exact L.prod_mem fun l _ => L.prod_mem fun j _ => sub_mem (hx j) (hx l)
  exact mul_mem (div_mem (pow_mem hm _) hd) (hx i)

theorem balance_equivariant (f : Ω →+* Ω) {g : Equiv.Perm Label} (hg : g ∈ A7)
    (hx : ∀ i, f (x i) = x (g i)) (i : Label) : f (balance x i) = balance x (g i) := by
  have he : f ∘ x = x ∘ g := funext hx
  have hm : f (moment x) = moment x := by
    simp only [moment,map_sum,map_pow,hx]
    exact Equiv.sum_comp g (fun j => x j ^ 2)
  rw [balance,map_mul,map_div₀,map_pow,hm,map_delta,he,delta_even x hg,hx]
  rfl

theorem balance_map {M : Type} [Field M] (f : Ω →+* M) (x : Label → Ω) :
    f ∘ balance x = balance (f ∘ x) := by
  funext i
  simp only [Function.comp_apply,balance,moment,map_mul,map_div₀,map_pow,map_delta,map_sum]

theorem balance_bound [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (x : Label → Ω) (e : Equiv.Perm Label) (h : ∀ i, x (e i) = -x i) (hi : Function.Injective x) :
    Algebra.trdeg k (unorderedField k (balance x)) ≤ 2 := by
  obtain ⟨j,hj⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact (by decide : (0:Label) ≠ 1) (hi (by rw [hh,hh]))
  let y (i) := (x j)⁻¹ * x i
  have he : balance y = balance x := balance_scale (inv_ne_zero hj) x
  have hh (i) : y (e i) = -y i := by simp [y,h]
  rw [← he]
  exact unordered_bound (sparse_seven_bound k y e hh j (inv_mul_cancel₀ hj)) (balance_mem k y)

end Septic.Torus
