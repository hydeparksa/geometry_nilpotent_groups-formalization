module

public import QINilpotent.PaperI.UpperCorrection.Difference

/-! Cost of the corrected change of base. The endpoint terms have three visible factors, and the remaining product uses the improved right-hand increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Loops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A : Diagonal T ι}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U} {β : ι → Hilbert μ} {s : ℝ}
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ U]
variable (h : Equations R e Y B) (hy : B.i ∈ T.common)
    (zero : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0)
variable (D : Slopes R A e Y s β)
include D
variable {σ : DyadicLaw G} {b : ℝ} (I : Letter e σ S Y 2)
    (m : Measured σ R A.coordinates (fun _ => b))

include m in
omit [IsTopologicalGroup G] in
theorem Slopes.initial (hf : Boxes μ σ 2 R.f) (le : b ≤ 4) :
    BoxCost (2+2) (sample σ (adjustedDensity A h β)) :=
  fun K hK => (density_box h hf (by norm_num) A.coordinates K hK).sub
    ((D.box m K hK).raise (by linarith))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ U] [IsProbabilityMeasure μ] in
theorem Slopes.arm (j : ι) : ArmCost (s/2) (fun t : ℝ =>
    (R.second (A.e j)).field (e.exp (t • Y)) - t • β j) := by
  obtain ⟨K,hK,hs⟩ := D.growth j
  exact ⟨K,hK,fun r hr t ht => hs r hr t (by rw [abs_of_nonneg ht.1]; exact ht.2)⟩

include hy zero m I in
theorem Slopes.incoming (le : b+b ≤ s) :
    IncomingCost e σ S Y 2 (b+s) (adjustedDensity A h β) := by
  intro K hK
  have hf (j : ι) := ((m (.inl j) K hK).incoming.product
    ((D.arm j).fresh I.nonneg R.P K (fun n g => σ.act n g))).raise
      (show b+2*(s/2) ≤ b+s by linarith)
  have he := endpoint_cost I m (d := b+s) (fun _ _ _ _ => by linarith) hK
  refine (he.add (CostOn.sum Finset.univ (fun j _ => hf j))).congr ?_
  exact fun _ _ _ => (D.difference h hy zero _ _).symm

end QINilpotent.PaperI.Upper
