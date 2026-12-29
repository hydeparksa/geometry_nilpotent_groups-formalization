module

public import QINilpotent.PaperI.AreaDoubled.Line

/-! Weak differentiation on a doubled letter separates two square errors and one mixed stationary product. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
variable [IsProbabilityMeasure μ] {F : ℕ → G → Hilbert μ}

noncomputable def withShifts (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (σ : DyadicLaw G)
    (P : Spatial S) (hs : S.Strong) (F : ℕ → G → Hilbert μ) (r : ∀ n, Regular (F n))
    (p : ℕ → Hilbert μ) (hp : ∀ n, All (p n)) : Family e μ :=
  paired ν (fun n g => product (F n g) (shifted σ S (p n) n g))
    (fun n => ((r n).product (shifted_regular σ P hs (hp n) n)).continuous)

omit [SFinite ν] [IsMulRightInvariant ν] [IsTopologicalGroup G] in
theorem window_residual (P : Spatial S) (hs : S.Strong) (rf : ∀ n, Regular (normalised σ 1 f n))
    (k : ReturnWindow e S X 2 1 y q b) :
    withShifts (e := e) ν σ P hs (normalised σ 1 f) rf
        (raise (fun n => y - b n)) k.raise_bound.all =
      withShifts ν σ P hs (sample σ f) ((regular_base (rf 0)).sample σ)
          (fun _ => y) (fun _ => k.velocity.all) -
        withShifts ν σ P hs (sample σ f) ((regular_base (rf 0)).sample σ) b k.diff := by
  unfold withShifts
  rw [← paired_sub]
  apply paired_congr
  intro n g
  have hf := (regular_base (rf 0)).all
  have hy : All y := k.velocity.all
  rw [raise,normalised_times σ P hf (hy.sub (k.diff n)),shifted,map_sub]
  exact product_sub (hf _) (P.all _ hy) (P.all _ (k.diff n))

theorem Letter.window_identity (I : Letter e σ S X 2) (law : smoothLaw e)
    (rf : ∀ n, Regular (normalised σ 1 f n)) (h : Velocity e S X f x)
    (hx : All x) (k : ReturnWindow e S X 2 1 y q b) :
    withShifts ν σ I.spatial I.strong (sample σ f) ((regular_base (rf 0)).sample σ)
        (fun _ => y) (fun _ => k.velocity.all) =
      withShifts ν σ I.spatial I.strong (normalised σ 1 f) rf
        (raise (fun n => y - b n)) k.raise_bound.all +
      (D law X (withShifts ν σ I.spatial I.strong (normalised σ 1 f) rf
        (lower q) k.lower_bound.all) - stationary ν σ I.strong (fun n => product (q n) x)) := by
  have hd := paired_derivative (ν := ν) (U := fun n g => shifted σ S (product (q n) x) n g +
    product (sample σ f n g) (shifted σ S (b n) n g)) law
    (fun n => ((rf n).product (shifted_regular σ I.spatial I.strong (k.lower_bound.all n) n)).continuous)
    (fun n => (shifted_cont σ I.strong (product (q n) x) n).add
      (((regular_base (rf 0)).sample σ n).product
        (shifted_regular σ I.spatial I.strong (k.diff n) n)).continuous)
    (I.window_product (regular_base (rf 0)).all h hx k)
  rw [paired_add (fun n => shifted_cont σ I.strong (product (q n) x) n)
    (fun n => (((regular_base (rf 0)).sample σ n).product
      (shifted_regular σ I.spatial I.strong (k.diff n) n)).continuous)] at hd
  rw [window_residual I.spatial I.strong rf k]
  unfold withShifts stationary
  rw [hd]
  abel

end QINilpotent.PaperI.Areas
