import Septic.CoordinateField
import Septic.RightChoice
import Septic.PairedAction

/-! Записка 50. Перенос матрицы, действия и уравнения правой стрелки в общее алгебраическое замыкание. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {T : IntermediateField E M}

def ambientFrame (H : Frame E) : Frame M :=
  ⟨H.a,H.b,H.c,H.e,H.determinant M⟩

theorem ambient_frame_le (H : Frame E) (hk : K ≤ E) :
    coordinates K (entries (ambientFrame H)) ≤ E := by
  have hh (i : Fin 4) : entries (ambientFrame H) i ∈ E := by
    fin_cases i
    · exact H.a.property
    · exact H.b.property
    · exact H.c.property
    · exact H.e.property
  exact coordinates_le hk (fun i j => E.div_mem (hh i) (hh j))

theorem ambient_paired [IsAlgClosed M] [Algebra.IsAlgebraic E M] [IsGalois E T]
    (π : A7 ≃* (T ≃ₐ[E] T)) {X Z : Label → T} (hp : PermutesSeven π X)
    (ht : PermutesSeven π Z) : PairedAction E (T.val ∘ X) (T.val ∘ Z) := by
  letI : IsAlgClosure E M := ⟨inferInstance,inferInstance⟩
  intro g
  let σ := (π g).liftNormal M
  refine ⟨σ,fun i => ?_,fun i => ?_⟩
  · exact ((π g).liftNormal_commutes M (X i)).trans (congrArg T.val (hp g i))
  · exact ((π g).liftNormal_commutes M (Z i)).trans (congrArg T.val (ht g i))

theorem ambient_on {H : Frame E} {X Y : Label → T} (hb : H.On X Y) :
    let B := ambientFrame H
    GraphEq (T.val ∘ X) (T.val ∘ Y) B.a B.b B.c B.e := by
  intro B i
  have he := congrArg T.val (hb i)
  rw [map_mul,map_add,map_add,map_mul,map_mul] at he
  exact he

theorem ambient_right {Y Z : Label → T} {δ p : T}
    (h : RightChoice k (squared Y) Z δ p) (hi : Function.Injective (squared Y))
    (hr : 3 ≤ crossRank k (squared Y)) :
    let y := T.val ∘ Y
    RightChoice k (squared y) (T.val ∘ Z) δ.val p.val ∧
      Function.Injective (squared y) ∧ 3 ≤ crossRank k (squared y) := by
  let j := T.val.restrictScalars k
  have he : squared (T.val ∘ Y) = j ∘ squared Y := by
    funext i
    exact (map_pow j (Y i) 2).symm
  dsimp only
  rw [he]
  exact ⟨h.map j,j.injective.comp hi,hr.trans_eq (crossRank_map j _).symm⟩

end Septic.Descent
