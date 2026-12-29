module

public import QINilpotent.PaperI.ExteriorReading.First
public import QINilpotent.PaperI.ExteriorMove.Transfer

/-! The first row of the table returns a window along the long
letter. This auxiliary window is independent of the exterior arm. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

include Q C h mom

theorem first_window :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T ι), Inside T (b.D C) J w →
    ∀ i, ∀ Y ∈ FirstMap.inner (avg θ) I, V.p (avg θ Y) = A.s i →
    ∀ Z₀ ∈ FirstMap.inner (avg θ) I, V.p (avg θ Z₀) = A.e i →
    Scaling.Additive S (regular e S θ V (A.x i)) →
    LongLetter C m Y (e.ad Z₀ Y) 5 (regular e S θ V (A.x i)) (integral_continuous h.strong) →
    ∃ p q, ReturnWindow e S Y 5 1 (eta V.p θ Y (A.x i)) p q := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins i Y hy mark Z₀ hZ act add long
  let k := c+m+1
  let W := Geometry.Free.model (Bool → ℝ) (show 0 < k by unfold k; omega)
  let v := Ordered.Data.basis Bool
  have lc : c ≤ k := by unfold k; omega
  have lm : m ≤ k := by unfold k; omega
  let π := W.hom C lc (v.constr ℝ fun j => cond j Y Z₀)
  let a := fun j : Bool => cond j (5:ℝ) 3
  have ha (j : Bool) : 0 < a j := by cases j <;> norm_num [a]
  let σ := weighted W.substitution v a
  apply Transport.with_haar W.H
  intro _ _ ν _ _ _ _ _ _ hν
  let Z := fun j : Bool => cond j Y Z₀
  have hz (a : Bool) : Z a ∈ FirstMap.inner (avg θ) I := by cases a; exact hZ; exact hy
  obtain ⟨sys⟩ := Loops.free_system Q C h mom W v Z lc lm I V hn p kill hz
  let f := fun l g => Scalar.integral e S ((eta V.p θ).flip l) (π g)
  have lift (l : Dual ℝ U) (t : ℝ) (a : Bool) :
      Ray W.e f (W.i (v a)) l t ↔ RayPower e (w l) (Z a) t :=
    power_on_letter C W v Z lc (w := w l) a
  have raw : RawRows W.e (fun a => W.i (v a)) f := fun l a =>
    (lift _ _ _).mpr ((inner_bounds (D := D) C h mom I V hn).raw l (Z a))
  have mem : Y ∈ FirstMap.over (avg θ) V T.first := by
    refine ⟨hy,?_⟩
    change V.p (avg θ Y) ∈ T.first
    rw [mark]; exact A.s_mem i
  have onY := C.exp_mem (b.over_closed V T.first)
  have full (x : ℝ) (hx : 1/3 < x) :=
    (lift (A.x i) x false).mpr ((ins.active A i hx).ray (b.exp_mem C) hZ (by linarith))
  have pas (x : ℝ) (hx : 1/5 < x) :=
    (lift (A.x i) x true).mpr ((ins.passive A i hx).ray onY mem (by linarith))
  have meas (x : ℝ) (hx : 2/3 < x) :=
    (lift (A.p i) x true).mpr ((ins.measured A i hx).ray onY mem (by linarith))
  have list := weighted_letters W.substitution v a ha
  obtain ⟨_,_,sh⟩ := list.shrinks W.H v
  have y : Corresponds W.e σ π e (W.i (v true)) Y 5 := maps_letter C W v lc Z a ha true
  have z : Corresponds W.e σ π e (W.i (v false)) Z₀ 3 := maps_letter C W v lc Z a ha false
  have hπ : Continuous π := W.cont _ _ _
  have br := z.ad y W.H.smooth C.smooth hπ
  rw [show (3:ℝ)+5=2*(5-1) by norm_num] at br
  obtain ⟨N,high⟩ := PairPower.move (hf := integral_continuous (α := (eta V.p θ).flip (A.x i)) h.strong)
    W.H add h.strong h.acts.spatial hπ sh hν y br long.power
  have eq := physical_row h.strong hπ sys ν σ (A.x i) 1
  erw [← eq] at high
  have hh := read_first A i W.H v sys hν raw list full pas meas act mark high
  have box : BoxCost 5 (sample σ (sys.R.row (A.x i))) := by
    refine sys.row_box W.H v list _ (fun j => ⟨1,?_,raw _ _⟩)
    cases j <;> norm_num [a]
  obtain ⟨x,hx⟩ := sys.windows W.H v list hν box zero_lt_one hh
  obtain ⟨y,hy⟩ := hx true (by norm_num [a])
  rw [physical_speed h.strong (W.letter C lc v Z) sys] at hy
  refine ⟨x,y,hy.velocity,?_,hy.primitive,hy.residual⟩
  intro n
  have he := hy.derivative n
  change HasDerivAt (fun t : ℝ => S.T (π (W.e.exp (t • W.i (v true)))) (x n)) (y n) 0 at he
  simp only [π,W.letter C lc v] at he
  exact he

end Exterior

end QINilpotent.PaperI
