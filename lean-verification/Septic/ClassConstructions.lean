import Septic.AbelEquiv
import Septic.ClassTransfer

/-! Записка 49, §7. Гомоморфизмы с явным построением из отображений кривых. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F : Type} [Field F] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
open WeierstrassCurve Affine Twist

/-- Разрешены прямой и обратный образы из конструкции через норму и ветвление,
изоморфизм Абеля для коротких моделей, групповые операции и конечные произведения. -/
inductive Built (F : Type) [Field F] :
    {A B : Type} → [AddCommGroup A] → [AddCommGroup B] → (A →+ B) → Prop where
  | zero {A B : Type} [AddCommGroup A] [AddCommGroup B] : Built F (0 : A →+ B)
  | add {A B : Type} [AddCommGroup A] [AddCommGroup B] {f g : A →+ B} :
      Built F f → Built F g → Built F (f+g)
  | neg {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A →+ B} :
      Built F f → Built F (-f)
  | comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      {f : B →+ C} {g : A →+ B} : Built F f → Built F g → Built F (f.comp g)
  | prod {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      {f : A →+ B} {g : A →+ C} : Built F f → Built F g → Built F (f.prod g)
  | coprod {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      {f : B →+ A} {g : C →+ A} : Built F f → Built F g → Built F (f.coprod g)
  | tuple {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
      {B : Type} [AddCommGroup B] {f : B →+ ((i : ι) → A i)}
      {g : (i : ι) → B →+ A i} :
      (∀ i, Built F (g i)) → (∀ b i, f b i = g i b) → Built F f
  | projection {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
      (i : ι) (f : ((k : ι) → A k) →+ A i) : (∀ t, f t = t i) → Built F f
  | push {M K : Type} [Field M] [Field K] [Algebra F M] [Algebra F K]
      [IsAlgClosed F] [CharZero M] [CharZero K]
      (h : CurveField F M) (hK : CurveField F K) (j : M →ₐ[F] K) :
      Built F (transfer h hK j).push
  | pull {M K : Type} [Field M] [Field K] [Algebra F M] [Algebra F K]
      [IsAlgClosed F] [CharZero M] [CharZero K]
      (h : CurveField F M) (hK : CurveField F K) (j : M →ₐ[F] K) :
      Built F (transfer h hK j).pull
  | abel {M : Type} [Field M] [Algebra F M] [IsAlgClosed F] [CharZero F] [CharZero M]
      {p : F} {x y : M} {o : Place F M} (h : Chart p x y o) :
      Built F h.abelEquiv.toAddMonoidHom
  | abelInv {M : Type} [Field M] [Algebra F M] [IsAlgClosed F] [CharZero F] [CharZero M]
      {p : F} {x y : M} {o : Place F M} (h : Chart p x y o) :
      Built F h.abelEquiv.symm.toAddMonoidHom

theorem Built.sub {f g : A →+ B} (hf : Built F f) (hg : Built F g) : Built F (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Built.scale {f : A →+ B} (hf : Built F f) (n : ℕ) : Built F (n • f) := by
  induction n with
  | zero => rw [zero_smul];exact .zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

theorem Built.sum {ι : Type} (s : Finset ι) {f : ι → A →+ B}
    (hf : ∀ i, Built F (f i)) : Built F (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (hf i).add ih

def BuiltFactor (F A B : Type) [Field F] [AddCommGroup A] [AddCommGroup B] : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (i : A →+ B) (p : B →+ A),
    Built F i ∧ Built F p ∧ ∀ z, p (i z) = d • z

theorem BuiltFactor.factor (h : BuiltFactor F A B) : Factor A B := by
  obtain ⟨d,hd,i,p,_,_,he⟩ := h
  exact ⟨d,hd,i,p,he⟩

end Septic.Pic
