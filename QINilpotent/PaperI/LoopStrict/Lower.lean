module

public import QINilpotent.PaperI.LoopStrict.LowerRow

/-! The span of the passive bracket rows yields the lower bound for the regular power. -/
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

theorem lower_iff {t s : ℝ} (ht : t ≤ 1/2) (hs : 0 ≤ s) :
    t/(2-t) ≤ s ↔ t ≤ 2*s/(1+s) := by
  rw [div_le_iff₀ (by linarith : 0 < 2-t),le_div_iff₀ (by linarith : 0 < 1+s)]
  constructor <;> intro h <;> nlinarith

include Q C h mom in
set_option maxHeartbeats 600000 in
theorem strict_lower :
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
      t/(2-t) ≤ s := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers t s
  have bounds := inner_bounds (D := D) C h mom I V hn
  have sub : b₀.DOver V C (tensor V p).first ≤ b₀.D C := fun _ h => h.1
  have hp := initial_whole powers bounds.rows
  have hq := initial_passive powers (bounds.rows.restrict sub)
  have T := prices_height _ _ _ (by norm_num) hp
  have P := prices_height _ _ _ (by norm_num) hq
  have ht : t ≤ 1/2 := Height.le (by norm_num) hp
  have hs : 0 ≤ s := P.nonneg
  apply (lower_iff ht hs).mpr
  refine generators_bound f bounds.rows T (by positivity) ?_
  rintro l ⟨i,_,y,hy,rfl⟩
  have hl := passive_regular hy (f.e i)
  obtain ⟨Y,hY⟩ := b₀.marking_onto V y
  have hm : Y.val ∈ FirstMap.over (avg θ) V (tensor V p).first :=
    ⟨Y.property,show FirstMap.marking (avg θ) V Y ∈ (tensor V p).first by rwa [hY]⟩
  have hh := lower_row Q C h mom I V hn p kill f powers (f.e i) Y.val hm
  change V.p (avg θ Y.val) = y at hY
  dsimp only at hh
  rw [hY] at hh
  exact (lower_iff (Height.le (by norm_num) (hp _ hl)) hs).mp
    (hh.trans (row_le_regular _ _ _ P hl))

end QINilpotent.PaperI.Loops
