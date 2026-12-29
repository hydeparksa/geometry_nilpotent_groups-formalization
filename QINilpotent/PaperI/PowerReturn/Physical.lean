module

public import QINilpotent.PaperI.PowerReturn.Gain

/-! On a spanning list the mixed tensor row with any short marking improves every short flow, including a different one. -/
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
variable {F : Cocycle μ G d}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)

variable {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
variable {ι : Type*} [Fintype ι] (X : Option ι → L)

include Q C h mom in
theorem physical_gain :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_span : FirstMap.inner (avg θ) I ≤ Submodule.span ℝ (range X)),
    let F₀ := residual S θ V C (h.firstMap D C I hn)
    let T := tensor V p
    let z := fun j => V.p (avg θ (X j))
    Vanishes T ⊤ (chain F₀ 1) (chain F₀ 1) → chain F₀ 2 ≤ T.common →
    z none ∈ chain F₀ 1 → ∀ j k : ι,
    RayGain e (errorSize V (lead T (z none) (z (some j))) e S θ) (X (some k)) := by
  classical
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill hx span F₀ T z last common hy j k
  let n := c+m+1
  obtain ⟨W⟩ := Free.exists_model (Option ι → ℝ) (show 0 < n by unfold n; omega)
  let v := Pi.basisFun ℝ (Option ι)
  have hc : c ≤ n := by unfold n; omega
  have hm : m ≤ n := by unfold n; omega
  obtain ⟨sys⟩ := free_system Q C h mom W v X hc hm I V hn p kill hx span
  have b := h.firstMap D C I hn
  have bounds := inner_bounds (D := D) C h mom I V hn
  obtain ⟨ε,rays⟩ := bounds.slow W v X hc (m := z)
    (u := fun l g => Scalar.integral e S ((eta V.p θ).flip l) g)
    (fun _ _ _ => rfl) (b.exp_mem C) (C.exp_mem (b.over_closed V (chain F₀ 1)))
    hx ⟨hx none,hy⟩ last common hy
  have letters := weighted_letters W.substitution v (slowLengths ε) (slow_positive rays.small)
  obtain ⟨a,ha,ha',hh⟩ := sys.slow_gain W.H v rays letters j k
  exact ⟨a,ha,ha',(power_on_letter C W v X hc (w := errorSize V (lead T (z none)
    (z (some j))) e S θ) (some k)).mp hh⟩

end QINilpotent.PaperI.Powers
