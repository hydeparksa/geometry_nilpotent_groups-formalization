module

public import QINilpotent.PaperII.QuotientModel.Factor

/-! Real quotients of the two models agree with the matrix brackets up to their last non-zero layer. The complexification is used only on the generators. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open LieAlgebra.SemiDirectSum

variable {K ι N W : Type*} [Field K] [DecidableEq ι] {A : Datum ι} {o : ι}
    [LieRing N] [LieAlgebra K N] [LieRing W] [LieAlgebra K W]
    {C : Pair K N} {r : Chevalley K (A.base o) N} {z : N}
    {ψ : C.P →ₗ[K] W} {F : Node o → LieDerivation K W W}
    {h : PeriodicModel.Highest C r z} {a b : N} {U V : LieDerivation K W W}
namespace Target
variable [CharZero K] [FiniteDimensional K N] (t : Target h ψ F) (e : Layers C r z)
variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {θ : D.P →ₗ[ℝ] M}
    [Algebra ℝ K] [LieAlgebra ℝ N] [IsScalarTower ℝ K N]
    [LieAlgebra ℝ W] [IsScalarTower ℝ K W]
    {i : L →ₗ⁅ℝ⁆ N} {j : M →ₗ⁅ℝ⁆ W}
include t e

theorem descends (k : Function.Injective j) (p : ∀ x : D.P, i x.val ∈ C.P)
    (l : ∀ x : D.P, ψ ⟨i x.val,p x⟩ = j (θ x)) : Respects θ := by
  obtain ⟨g,b⟩ := t.factors e
  have a : Agrees θ e.evaluation g i j := by
    intro x
    have m : i x.val ∈ C.part 1 := by rw [C.part_one]; exact p x
    obtain ⟨u,f⟩ := (e.identified.layerEquiv 1 one_pos).surjective ⟨i x.val,m⟩
    have r : e.evaluation.map u.val = i x.val :=
      (e.identified.applies 1 one_pos u).symm.trans (congrArg Subtype.val f)
    let w : upper K A o := ⟨u.val,layer_le one_pos u.property⟩
    refine ⟨w,u.property,r,?_⟩
    obtain ⟨v,q,d⟩ := t.on_first e u.property
    have y : v = ⟨i x.val,p x⟩ := Subtype.ext (q.symm.trans r)
    apply inl_injective (action K W)
    rw [b,← l,← y]
    exact d
  exact a.respects e.identified k

theorem comparison (k : Function.Injective j) (p : ∀ x : D.P, i x.val ∈ C.P)
    (l : ∀ x : D.P, ψ ⟨i x.val,p x⟩ = j (θ x)) (c : Compatible θ) (s : OrthogonalModel.SimpleEven D) :
    Comparison θ := ⟨t.descends e k p l,c,s⟩

end Target

end QINilpotent.PaperII.RealLayers
