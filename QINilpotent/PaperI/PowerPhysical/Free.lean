module

public import QINilpotent.PaperI.PowerAdapted.Groups
public import QINilpotent.PaperI.AreaRows.Actual

/-! The common first increment, scalar potentials and initial gains for any measurement killing the fourth ideal. -/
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

variable {P ι U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {k : ℕ} (W : Free.Model P k) (v : Basis ι ℝ P) (X : ι → L) (lc : c ≤ k) (lm : m ≤ k)
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

include Q C h mom lc lm in
theorem free_measured :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : M →ₗ[ℝ] Z) (_kill : ∀ z ∈ fourth I, q z = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_span : FirstMap.inner (avg θ) I ≤ Submodule.span ℝ (range X)),
    let r := W.hom C lc (v.constr ℝ X)
    let u := fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g)
    let F₀ := residual S θ V C (h.firstMap D C I hn)
    Nonempty (Measured (action S r) W.e (fun j => W.i (v j))
      ((V.p.comp (avg θ)) ∘ X) (tensor V q) u) ∧
    RawRows W.e (fun j => W.i (v j)) u ∧
    ∃ γ ∈ Ico (0:ℝ) 1, Improved W.e (fun j => W.i (v j)) u (chain F₀ 1) γ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q kill hx span r u F₀
  let b := h.firstMap D C I hn
  have bounds := inner_bounds (D := D) C h mom I V hn
  obtain ⟨γ,hg,lt,gain⟩ := bounds.first
  refine ⟨⟨⟨fun l => tensor V (l.comp q),fun _ _ _ _ => rfl,fun l => ?_⟩⟩,
    fun l j => ?_,γ,⟨hg,lt⟩,fun l hl j => ?_⟩
  · exact (free_system Q C h mom W v X lc lm I V hn (l.comp q)
      (fun z hz => by rw [LinearMap.comp_apply,kill z hz,map_zero]) hx span).some
  · exact (power_on_letter C W v X lc (w := errorSize V l e S θ) j).mpr (bounds.raw l _)
  · exact (power_on_letter C W v X lc (w := errorSize V l e S θ) j).mpr
      ((gain l hl).ray (b.exp_mem C) (hx j) hg)

end QINilpotent.PaperI.Powers
