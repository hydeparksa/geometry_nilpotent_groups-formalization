module

public import QINilpotent.PaperI.AuditLoop.Relative

/-! Paper I §10, le:loop and co:strict with the exact ratio (n + 2)/(n + 1) when the inner group has class at most n + 2. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {ι : Type*} [Fintype ι] (hc : OnCompacts μ F.b)

include Q C h mom hc

theorem loop_inner {n : ℕ} :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      series (restrict C (b₀.exp_mem C)) (n+2) = ⊥ →
      ∀ Y ∈ derived e (FirstMap.inner (avg θ) I),
      let l := reader V p (A.ref Y)
      let s := threshold (PowerOn (b₀.DOver V C (tensor V p).first) (g l))
      let w := threshold (RayPower e (g l) Y)
      l ∈ (Traces.radical (tensor V p)).dualAnnihilator →
      s ≤ (2 - ratio n*s)*w ∧
        ((∀ X ∈ FirstMap.over (avg θ) V (tensor V p).first, e.ad X Y = 0) →
          s ≤ (2 - 2*s)*w) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn A p kill f b₀ g powers stop Y hY l s w hl
  have q := loop_bound Q C h mom hc I V hn A p kill f powers
  refine ⟨q _ (ratio_bounds n) _ hY hl (fun X hX b hb => ?_),fun eq => ?_⟩
  · exact relative_inner C (b₀.exp_mem C) stop hX.1 hY hb
  · apply q 2 ⟨by norm_num,le_rfl⟩ _ hY hl
    intro X hX b _
    rw [drop_two]
    exact relative_commute (eq X hX)

theorem strict_inner {n : ℕ} :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      series (restrict C (b₀.exp_mem C)) (n+2) = ⊥ →
      let t := regularCost (tensor V p) (b₀.D C) g
      let s := regularCost (tensor V p) (b₀.DOver V C (tensor V p).first) g
      Strict (ratio n) t s ∧
      t ≤ 1/(1+ratio n) ∧ t < 1/2 ∧ s ≤ 1/(1+2*ratio n) ∧ s < 1/3 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill f b₀ g powers stop t s
  have st : Strict (ratio n) t s := by
    apply strict_of_relative Q C h mom hc I V hn p kill f powers (ratio n) (ratio_bounds n)
    intro X hX Y hY Z hZ b hb
    exact relative_inner C (b₀.exp_mem C) stop hZ.1
      (Submodule.subset_span ⟨X,hX,Y,hY.1,rfl⟩) hb
  exact ⟨st,st.t_le,st.t_lt,st.s_le,st.s_lt⟩

end QINilpotent.PaperI.Loops
