module

public import QINilpotent.PaperI.LoopWord.Infimum
public import QINilpotent.PaperI.LoopMark.Actual

/-! Combining the two loop estimates gives a separate strict comparison for every passive bracket row. -/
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

include Q C h mom hc in
set_option maxHeartbeats 800000 in
theorem loop_row :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      ∀ α ∈ Ioc (1:ℝ) 2,
      ∀ X ∈ FirstMap.inner (avg θ) I,
      ∀ Y ∈ FirstMap.over (avg θ) V (tensor V p).first,
      let l := ((tensor V p).T.flip (V.p (avg θ X))).flip (V.p (avg θ Y))
      let t := threshold (PowerOn (b₀.D C) (g l))
      let s := threshold (PowerOn (b₀.DOver V C (tensor V p).first) (g l))
      (∀ Z ∈ FirstMap.over (avg θ) V (tensor V p).first,
        ∀ b : ℝ, b ≤ 2 → Relative e Z (e.ad X Y) b (drop α b)) →
      s ≤ t/(1+α*t) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers α ha X hX Y hY l t s relative
  obtain ⟨A⟩ := second_mark D C h I V hn
  have he : reader V p (A.ref (e.ad X Y)) = l := by
    rw [reader_congr V p kill (A.ad X Y)]
    apply LinearMap.ext
    intro x
    rw [reader_bracket V p kill (A.inner hX) (A.inner hY.1),A.agree,A.agree]
    rfl
  have hl : l ∈ (Traces.radical (tensor V p)).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun _ hz => hz _ _ hY.2
  have hZ : e.ad X Y ∈ derived e (FirstMap.inner (avg θ) I) :=
    Submodule.subset_span ⟨X,hX,Y,hY.1,rfl⟩
  have loop := loop_bound Q C h mom hc I V hn A p kill f powers α ha _ hZ
  dsimp only at loop
  rw [he] at loop
  have bounds := inner_bounds (D := D) C h mom I V hn
  have sub : b₀.DOver V C (tensor V p).first ≤ b₀.D C := fun _ h => h.1
  have hp := initial_whole powers bounds.rows l hl
  have hq := initial_passive powers (bounds.rows.restrict sub) l hl
  have T := group_height (by norm_num) hp
  have S := group_height (by norm_num) hq
  refine combine_loop ha T.nonneg ⟨S.nonneg,Height.le (by norm_num) hq⟩
    (loop hl relative) ?_
  intro hs
  refine mixed_ray C (b₀.exp_mem C) (bounds.length l) hX hY.1 T.nonneg hs
    (fun _ hx => (T.above hx).ray (b₀.exp_mem C) hX (T.nonneg.trans hx.le)) ?_
  exact fun _ hy => (S.above hy).ray (C.exp_mem (b₀.over_closed V (tensor V p).first))
    hY (S.nonneg.trans hy.le)

end QINilpotent.PaperI.Loops
