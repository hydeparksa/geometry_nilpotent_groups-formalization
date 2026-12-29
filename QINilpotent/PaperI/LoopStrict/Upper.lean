module

public import QINilpotent.PaperI.LoopWord.Commuting
public import QINilpotent.PaperI.LoopInfimum.Span

/-! The comparison estimate passes from individual rows to the common powers by linearity and monotonicity. -/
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

theorem fraction_mono {α r t : ℝ} (ha : 0 ≤ α) (hr : 0 ≤ r) (ht : r ≤ t) :
    r/(1+α*r) ≤ t/(1+α*t) := by
  have ht' := hr.trans ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

include Q C h mom hc in
set_option maxHeartbeats 600000 in
theorem strict_upper :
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
      let t := regularCost (tensor V p) (b₀.D C) g
      let s := regularCost (tensor V p) (b₀.DOver V C (tensor V p).first) g
      (∀ X ∈ FirstMap.inner (avg θ) I,
        ∀ Y ∈ FirstMap.over (avg θ) V (tensor V p).first,
        ∀ Z ∈ FirstMap.over (avg θ) V (tensor V p).first,
        ∀ b : ℝ, b ≤ 2 → Relative e Z (e.ad X Y) b (drop α b)) →
      s ≤ t/(1+α*t) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers α ha t s relative
  have bounds := inner_bounds (D := D) C h mom I V hn
  have sub : b₀.DOver V C (tensor V p).first ≤ b₀.D C := fun _ h => h.1
  have hr := bounds.rows.restrict sub
  have hp := initial_whole powers bounds.rows
  have hq := initial_passive powers hr
  have T := prices_height _ _ _ (by norm_num) hp
  have ht : 0 ≤ t := T.nonneg
  have hα : 0 ≤ α := by linarith [ha.1]
  refine generators_bound f hr (prices_height _ _ _ (by norm_num) hq) (by positivity) ?_
  rintro l ⟨i,_,y,hy,rfl⟩
  have hl := passive_regular hy (f.e i)
  obtain ⟨X,hX⟩ := b₀.marking_onto V (f.e i)
  obtain ⟨Y,hY⟩ := b₀.marking_onto V y
  have hm : Y.val ∈ FirstMap.over (avg θ) V (tensor V p).first :=
    ⟨Y.property,show FirstMap.marking (avg θ) V Y ∈ (tensor V p).first by rwa [hY]⟩
  have hh := loop_row Q C h mom hc I V hn p kill f powers α ha X.val X.property
    Y.val hm (relative _ X.property _ hm)
  change V.p (avg θ X.val) = f.e i at hX
  change V.p (avg θ Y.val) = y at hY
  dsimp only at hh
  rw [hX,hY,passive_flip hy] at hh
  exact hh.trans (fraction_mono hα (group_height (by norm_num) (hp _ hl)).nonneg
    (row_le_regular _ _ _ T hl))

end QINilpotent.PaperI.Loops
