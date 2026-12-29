module

public import QINilpotent.PaperI.PowerMark.Pull

/-! A letter differentiates in its prescribed physical direction. Its reference and stationary velocity belong to the same ideal. -/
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
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart A W}
    {X : L} {Y : M} {w : W}
    (mom : ∀ t, PolyMoments μ (rep (θ t))) (hx : mean μ (θ X) ∈ N) (hy : Y ∈ N)
    (phys : ∀ t : ℝ, r (a.exp (t • w)) = e.exp (t • X))
    (mark : ∀ t : ℝ, s (a.exp (t • w)) = d.exp (t • Y))

noncomputable def direction :
    Direction (onList Q C h hN hn hr inner hs image) a w where
  Y := Y
  Z := rep (θ X)
  hY := hy
  hZ := (hn X).mono fun _ hz => by simpa only [sub_add_cancel] using N.add_mem hz hx
  moments := mom X
  mark := mark
  velocity := by
    change Rate μ (fun t => F.b (r (a.exp (t • w)))) _ _
    simp_rw [phys]
    exact h.velocity X

end QINilpotent.PaperI.Powers
