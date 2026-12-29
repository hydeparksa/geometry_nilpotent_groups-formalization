module

public import QINilpotent.PaperI.LoopStrict.Bounds

/-! Paper I §10, co:strict. The general ratio uses the certified class bound plus two. On commuting rectangles the ratio is two. -/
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

theorem strict_of_relative :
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
      Strict α t s := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers α ha t s relative
  have bounds := inner_bounds (D := D) C h mom I V hn
  have sub : b₀.DOver V C (tensor V p).first ≤ b₀.D C := fun _ h => h.1
  have hp := initial_whole powers bounds.rows
  have hq := initial_passive powers (bounds.rows.restrict sub)
  exact ⟨ha,⟨(prices_height _ _ _ (by norm_num) hp).nonneg,Height.le (by norm_num) hp⟩,
    ⟨(prices_height _ _ _ (by norm_num) hq).nonneg,Height.le (by norm_num) hq⟩,
    strict_lower Q C h mom I V hn p kill f powers,
    strict_upper Q C h mom hc I V hn p kill f powers α ha relative⟩

theorem strict :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      let t := regularCost (tensor V p) (b₀.D C) g
      let s := regularCost (tensor V p) (b₀.DOver V C (tensor V p).first) g
      Strict (ratio c) t s := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers t s
  apply strict_of_relative Q C h mom hc I V hn p kill f powers (ratio c) (ratio_bounds c)
  intro X _ Y _ Z _ b hb
  rw [drop_ratio]
  exact relative_class C hb

theorem strict_commuting :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      let t := regularCost (tensor V p) (b₀.D C) g
      let s := regularCost (tensor V p) (b₀.DOver V C (tensor V p).first) g
      (∀ Z ∈ FirstMap.over (avg θ) V (tensor V p).first,
        ∀ Y ∈ derived e (FirstMap.inner (avg θ) I), e.ad Z Y = 0) →
      Strict 2 t s := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers t s commute
  apply strict_of_relative Q C h mom hc I V hn p kill f powers 2 ⟨by norm_num,le_rfl⟩
  intro X hX Y hY Z hZ b _
  rw [drop_two]
  exact relative_commute (commute Z hZ _ (Submodule.subset_span ⟨X,hX,Y,hY.1,rfl⟩))

end QINilpotent.PaperI.Loops
