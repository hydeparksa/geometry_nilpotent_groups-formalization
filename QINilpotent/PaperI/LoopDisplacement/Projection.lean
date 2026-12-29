module

public import QINilpotent.PaperI.LoopLength.Scale
public import QINilpotent.PaperI.PowerList.Physical

/-! Deleting the time letter is an endomorphism of the free group. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {A W : Type*} [Group A] [MetricSpace A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart A W}
    {w : Bool → W} {σ : DyadicLaw A} {b : ℝ} {P : A →* A}

structure Projection (a : ExpChart A W) (w : Bool → W) (P : A →* A) : Prop where
  cont : Continuous P
  space : ∀ t : ℝ, P (a.exp (t • w true)) = a.exp (t • w true)
  time : ∀ t : ℝ, P (a.exp (t • w false)) = 1

noncomputable def travel (b : ℝ) (j : Bool) : ℝ := cond j 1 b

theorem deletion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (F : Geometry.Free.Model V n) (v : Basis Bool ℝ V) :
    ∃ P : F.G →* F.G, Projection F.e (fun j => F.i (v j)) P := by
  let X := fun j : Bool => cond j (F.i (v true)) 0
  let P := F.hom F.H.central le_rfl (v.constr ℝ X)
  refine ⟨P,F.cont _ _ _,F.letter F.H.central le_rfl v X true,?_⟩
  intro t
  unfold P
  rw [F.letter F.H.central le_rfl v X false]
  simp [X,F.e.zero]

end QINilpotent.PaperI.Loops
