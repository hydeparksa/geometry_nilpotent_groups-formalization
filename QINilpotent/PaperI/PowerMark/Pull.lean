module

public import QINilpotent.PaperI.PowerTravel.Rays
public import QINilpotent.PaperI.MotionLog.Inner

/-! The physical homomorphism acts on the probability space. Pull back the logarithmic cocycle before any dilation. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable {A : Type*} [Group A] [MetricSpace A] {F : Cocycle μ G d}
    {N : Submodule ℝ M}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)
    (hN : d.ideal N) (hn : Cocycle.Concentrated N θ)
    {r : A →* G} (hr : Continuous r)
    (inner : ∀ g, mean μ (θ (e.exp.symm (r g))) ∈ N)
    {s : A →* H} (hs : Continuous s) (image : ∀ g, d.exp.symm (s g) ∈ N)

def pull (F : Cocycle μ G d) (r : A →* G) : Cocycle μ A d where
  b g := F.b (r g)
  shift g := F.shift (r g)
  mp g := F.mp _
  moments g := F.moments _
  rule g k := by rw [map_mul]; exact F.rule _ _

noncomputable def action (S : Action G (Hilbert μ)) (r : A →* G) : Action A (Hilbert μ) where
  T := S.T.comp r
  iso g := S.iso (r g)

noncomputable def onList : OnList μ A d N where
  F := pull F r
  S := action S r
  acts g := h.acts (r g)
  strong x := (h.strong x).comp hr
  log g l := ((log_approaches Q h.velocity C.smooth _).comp (hr.tendsto g)).linear l
  mem := log_inner D (u := r) h.velocity hN hn inner
  A := s
  cont := hs
  image := image

end QINilpotent.PaperI.Powers
