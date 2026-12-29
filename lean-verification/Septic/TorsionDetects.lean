import Septic.TangentHalf
import Septic.InfiniteHalves
import Septic.FinitePointKernel

/-! Записка 49, §7. Совместимый с вложениями гомоморфизм
определяется действием на всех точках порядка степени двойки. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p : F} {V : WeierstrassCurve F}

theorem infinite_torsion (hp : p ≠ 0) (hp' : p ≠ 1728) :
    {P : Points (model p) M | TwoPrimary P}.Infinite := by
  letI := model_elliptic hp hp'
  let W := (model p).baseChange M
  have hh (P : W.toAffine.Point) : ∃ Q : W.toAffine.Point, Q+Q = P :=
    half (by simp [W,WeierstrassCurve.map,model,short])
      (by simp [W,WeierstrassCurve.map,model,short]) P
  apply infinite_halves hh
  change ∃ C : W.toAffine.Point, C ≠ 0 ∧ C+C = 0
  have h (A : WeierstrassCurve M) [A.IsElliptic] (u : M) (he : A = short u) :
      ∃ C : A.toAffine.Point, C ≠ 0 ∧ C+C = 0 := by
    subst A
    exact order_two _
  exact h W _ (base_model (M := M) p)

theorem Natural.kernel (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    {f : Points (model p) M →+ Points V M} (h : Natural f) (hn : f ≠ 0) :
    (f.ker : Set (Points (model p) M)).Finite := by
  obtain ⟨x,y,ha,hx,h2⟩ := general_point hd hp hp'
  have hm : Moves F (Point.some ha) := ⟨x,rfl,hx⟩
  exact h.finite_kernel hd hf hm (Classical.byContradiction fun he => hn (h.kill hd hf hm h2 he))

theorem Natural.torsion_ext (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    {f g : Points (model p) M →+ Points V M} (h : Natural f) (h' : Natural g)
    (he : ∀ P, TwoPrimary P → f P = g P) : f = g := by
  have hu : Natural (f-g) := by
    intro σ P
    simp only [AddMonoidHom.sub_apply,h σ,h' σ,map_sub]
  by_contra hn
  have hh := hu.kernel hd hf hp hp' (sub_ne_zero.mpr hn)
  exact infinite_torsion (M := M) hp hp' (hh.subset fun P hP => sub_eq_zero.mpr (he P hP))

end Septic.Deformation
