module

public import QINilpotent.PaperI.HessianFields.Terms
public import QINilpotent.PaperI.AreaLetter.Velocity

/-! The unscaled cocycle and reference on a group of letters. The logarithms are required to lie in the same ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    {N : Submodule ℝ M} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X : L}

structure OnList (μ : Measure Ω) (G : Type*) [Group G] [MetricSpace G]
    (d : ExpChart H M) (N : Submodule ℝ M) where
  F : Cocycle μ G d
  S : Action G (Hilbert μ)
  acts : F.Acts S
  strong : S.Strong
  log : Varies μ F.b
  mem : ∀ g, ∀ᵐ ω ∂μ, F.b g ω ∈ N
  A : G →* H
  cont : Continuous A
  image : ∀ g, d.exp.symm (A g) ∈ N

variable (R : OnList μ G d N)

def OnList.ref (g : G) := d.exp.symm (R.A g)

structure Direction (R : OnList μ G d N) (e : ExpChart G L) (X : L) where
  Y : M
  Z : Ω → M
  hY : Y ∈ N
  hZ : ∀ᵐ ω ∂μ, Z ω ∈ N
  moments : PolyMoments μ Z
  mark : ∀ t : ℝ, R.A (e.exp (t • X)) = d.exp (t • Y)
  velocity : Rate μ (fun t => R.F.b (e.exp (t • X))) (fun _ => 0) Z

variable {R} (I : Direction R e X)

def Direction.actual (g : G) (ω : Ω) : M := I.Z (R.F.shift g ω)

noncomputable def Direction.passage [IsProbabilityMeasure μ] (g : G) : Passage d μ N where
  a := R.ref g
  b := R.F.b g
  Y := I.Y
  Z := I.actual g
  fresh t ω := R.F.b (e.exp (t • X)) (R.F.shift g ω)
  ref t := R.ref (g * e.exp (t • X))
  actual t := R.F.b (g * e.exp (t • X))
  ha := R.image g
  hb := ⟨R.F.moments g,R.mem g⟩
  hY := I.hY
  hZ := (R.F.mp g).quasiMeasurePreserving.ae I.hZ
  inside _ := (R.F.mp g).quasiMeasurePreserving.ae (R.mem _)
  velocity := I.velocity.shift (R.F.mp g)
  mark t := by simp only [OnList.ref,map_mul,I.mark,ExpChart.product,d.exp.apply_symm_apply]
  rule _ := R.F.rule _ _

end QINilpotent.PaperI.Powers
