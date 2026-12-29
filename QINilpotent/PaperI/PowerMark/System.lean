module

public import QINilpotent.PaperI.PowerMark.Centred

/-! A comparison system records the exact additive rows on the entire list, including any repeated or zero letters. -/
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

structure System (S : Action A (Hilbert μ)) (a : ExpChart A W) (w : ι → W)
    (m : ι → U) (T : Triple U ℝ) (u : Dual ℝ U → A → Hilbert μ) where
  R : Potential S T
  B : ι → Coefficients Ω U
  equations : ∀ j, Equations R a (w j) (B j)
  marks : ∀ j, (B j).i = m j
  rows : ∀ l, R.row l = u l
  centred : ∀ j l, (equations j).speed l ∈ (Space.fixed S ⊤).Wᗮ

include h D in
omit [IsTopologicalGroup A] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem physical_value :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (l : Dual ℝ U) (g : G) (_hg : avg θ (e.exp.symm g) ∈ I)
      (y : M) (_hy : V.p y = V.p (avg θ (e.exp.symm g))),
    ⇑(Scalar.integral e S ((eta V.p θ).flip l) g) =ᵐ[μ]
      fun ω => l (delta V y (F.b g ω)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn l g hg y hy
  have layer := pairing_layers D I V 0 (fun _ _ => rfl) 0
  have hz : ∀ z ∈ derived d I.toSubmodule, (l.comp V.p) z = 0 :=
    fun z h => (congrArg l (layer.kill _ h)).trans (map_zero _)
  have he := h.velocity.inner_ae D h.acts h.strong layer.ideal (l.comp V.p) hz
    ((Cocycle.concentrated_iff D I).mpr hn) g hg
  have eq : V.p y = V.p (mean μ (θ (e.exp.symm g))) := hy
  change ⇑(Scalar.integral e S ((fluct.comp θ).flip (l.comp V.p)) g) =ᵐ[μ] _
  simpa only [delta,LinearMap.comp_apply,map_sub V.p,eq] using! he

end QINilpotent.PaperI.Powers
