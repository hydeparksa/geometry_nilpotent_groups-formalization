module

public import QINilpotent.PaperII.FiniteSelection.Truncation

/-! The four finite selections in the manuscript. The slope is the highest horizontal value minus the printed cutoff. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table



namespace Table

def cutA : Ramp (Fin 2) := ⟨3,![0,5]⟩
def cutB : Ramp (Fin 3) := ⟨9,![8,0,4]⟩
def cutC₂ : Ramp (Fin 3) := ⟨13,![5,5,0]⟩
def cutC₃ : Ramp (Fin 3) := ⟨5,![0,0,7]⟩

def factorsA := pick cutA (midA 1) rootsA ∪ pick cutA (midA 2) rootsA

def factorsB := (spin.filter fun a => 0 < cutB.score a) ∪ pick cutB midB vecB

def factorsC₂ := pick cutC₂ (midC 1) shortC ∪ pick cutC₂ (midC 2) rootsC

def factorsC₃ := pick cutC₃ (midC 1) shortC ∪ pick cutC₃ (midC 2) rootsC ∪
  pick cutC₃ (midC 3) shortC

def indexA := tuple 6 ![4,2]
def indexB := tuple 10 ![2,6,10]
def indexC₂ := tuple 22 ![12,28,14]
def indexC₃ := tuple 24 ![16,32,12]

theorem totalA : total factorsA = indexA := by decide
theorem totalB : total factorsB = indexB := by decide
theorem totalC₂ : total factorsC₂ = indexC₂ := by decide
theorem totalC₃ : total factorsC₃ = indexC₃ := by decide

end Table

end QINilpotent.PaperII.Higher
