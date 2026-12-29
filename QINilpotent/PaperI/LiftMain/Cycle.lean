module

public import QINilpotent.PaperI.LiftCut.Exact

/-! Finite sums of pairs representing two-chains. The cycle condition depends only on the bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}

abbrev Chains (L : Type*) := L × L →₀ ℝ

noncomputable def read {T : Type*} [AddCommGroup T] [Module ℝ T] (f : L → L → T) :
    Chains L →ₗ[ℝ] T := Finsupp.linearCombination ℝ (fun i => f i.1 i.2)

noncomputable def boundary (e : ExpChart G L) : Chains L →ₗ[ℝ] L :=
  read (fun a b => e.ad a b)

omit [NormedAddCommGroup L] [NormedSpace ℝ L] in
theorem read_one {T : Type*} [AddCommGroup T] [Module ℝ T] (f : L → L → T) (a b : L) :
    read f (Finsupp.single (a,b) 1) = f a b := by rw [read,Finsupp.linearCombination_single,one_smul]

omit [NormedAddCommGroup L] [NormedSpace ℝ L] in
theorem read_apply {T : Type*} [AddCommGroup T] [Module ℝ T] (f : L → L → T) (z : Chains L) :
    read f z = ∑ i ∈ z.support, z i • f i.1 i.2 := Finsupp.linearCombination_apply _ _

theorem boundary_one (a b : L) :
    boundary e (Finsupp.single (a,b) 1) = e.ad a b := read_one _ a b

def Vanishes (e : ExpChart G L) (ω : ℕ → L → L → H) :=
  ∀ z, boundary e z = 0 → ∀ f : H →ₗ[ℝ] ℝ, Tendsto (fun j => f (read (ω j) z)) atTop (𝓝 0)

omit [NormedAddCommGroup L] [NormedSpace ℝ L] in
theorem read_mem {ω : L → L → H} (h : ∀ a b, ω a b ∈ N) (z : Chains L) :
    read ω z ∈ N := by
  rw [read_apply]
  exact N.toSubmodule.sum_mem fun i _ => N.smul_mem _ (h i.1 i.2)

end QINilpotent.PaperI.Mark
