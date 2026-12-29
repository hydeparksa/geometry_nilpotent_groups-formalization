module

public import QINilpotent.PaperI.PowerMark.Reference

/-! The derivative of the first row is centred against precisely the fixed vectors of the pulled back action. -/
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

variable [IsTopologicalGroup A] {W P ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {a : ExpChart A W} {i : P →ₗ[ℝ] W} {δ : Dilations A} {k : ℕ}
    (J : Stratified a δ i k) (v : Basis ι ℝ P) {U : Type*} [AddCommGroup U] [Module ℝ U]
    {r : A →* G} {s : A →* H} {X : ι → L} {Y : ι → M}
    (phys : ∀ j, ∀ t : ℝ, r (a.exp (t • i (v j))) = e.exp (t • X j))
    (mark : ∀ j, ∀ t : ℝ, s (a.exp (t • i (v j))) = d.exp (t • Y j))
variable (mom : ∀ t, PolyMoments μ (rep (θ t))) (hr : Continuous r) (hs : Continuous s)

omit [IsTopologicalGroup G] [IsTopologicalGroup A] [TopologicalSpace G] [MetricSpace A]
    [IsProbabilityMeasure μ] in
theorem pull_fixed {B : Subgroup G} [B.Normal] (S : Action G (Hilbert μ)) (onto : B ≤ r.range) :
    (Space.fixed (action S r) ⊤).W ≤ (Space.fixed S B).W := by
  intro u hu y hy
  obtain ⟨x,rfl⟩ := onto hy
  exact hu x (Subgroup.mem_top x)

include h C D in
omit [IsTopologicalGroup A] [MetricSpace A] in
theorem velocity_centred :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (b : FirstMap e (avg θ) I) (_onto : b.D C ≤ r.range) (x : L)
      (_hx : x ∈ FirstMap.inner (avg θ) I) (y : M) (_hy : V.p y = V.p (avg θ x))
      (l : Dual ℝ U) (u : Hilbert μ),
      ⇑u =ᵐ[μ] (fun ω => l (delta V y (rep (θ x) ω))) →
      u ∈ (Space.fixed (action S r) ⊤).Wᗮ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn b onto x hx y hy l u hu
  obtain ⟨B,hB⟩ := h.cuts C
  have he : u = fluct (θ x) (l.comp V.p) := by
    apply Lp.ext
    refine hu.trans ?_
    have eq : V.p y = V.p (mean μ (θ x)) := hy
    simpa only [delta,LinearMap.comp_apply,map_sub V.p,eq] using!
      (fluct_real (θ x) (l.comp V.p)).symm
  rw [he]
  refine Submodule.orthogonal_le (pull_fixed S onto)
    (inner_centred hn h.stationary (h.mc D C) hB C b ⟨x,hx⟩ _ ?_)
  intro z hz
  rw [LinearMap.comp_apply,V.kill _ hz,map_zero]

end QINilpotent.PaperI.Powers
