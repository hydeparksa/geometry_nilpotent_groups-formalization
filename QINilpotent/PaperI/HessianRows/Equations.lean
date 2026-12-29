module

public import QINilpotent.PaperI.HessianRows.Second

/-! Separate the terms differentiated once from the middle area in the ordered Hessian. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open LieSubmodule

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)

def delta (Y Z : M) : U := V.p (Z-Y)

def remainder (Y Z : M) : M := Z-Y-V.s (delta V Y Z)

theorem remainder_mem {Y Z : M} (hY : Y ∈ I) (hZ : Z ∈ I) :
    remainder V Y Z ∈ second I := by
  simpa only [remainder,delta,neg_sub] using! (second I).neg_mem (V.diff _ (I.sub_mem hZ hY))

noncomputable def lower (x : U) (Y Z : M) : ℝ := secondRow V p x (remainder V Y Z)

noncomputable def kRhs (x f : U) (Y Z : M) : ℝ :=
  lower V p x Y Z + (tensor V p).T x f (V.p Y + (1/2 : ℝ) • delta V Y Z)

noncomputable def affineTerm (f : U) (Y Z : M) : ℝ :=
  p (remainder V Y Z) + secondRow V p f (Z - (1/2 : ℝ) • V.s (delta V Y Z))

noncomputable def weakTerm (f : U) (Y Z : M) : ℝ :=
  affineTerm V p f Y Z + (tensor V p).T f f (delta V Y Z) / 3

noncomputable def principal (i f : U) (K : M) : ℝ :=
  -secondRow V p i K + (tensor V p).T f f i / 2

noncomputable def ordered (i f : U) (Y Z : M) : ℝ :=
  -(tensor V p).T i f (V.p Y) + (tensor V p).T f (delta V Y Z) i - lower V p i Y Z

theorem ordered_identity (i f : U) (Y Z : M) :
    -kRhs V p i f Y Z +
      ((tensor V p).T (delta V Y Z) f i + (tensor V p).T f (delta V Y Z) i) / 2 =
        ordered V p i f Y Z := by
  let T := tensor V p
  have he := T.cyclic i f (delta V Y Z)
  rw [T.skew _ i f] at he
  unfold kRhs ordered
  simp only [map_add,map_smul,smul_eq_mul]
  dsimp only [T] at he
  linarith

end QINilpotent.PaperI.Powers
