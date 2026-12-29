module

public import QINilpotent.PaperI.AreaHigh.Theorem

/-! A return window records a primitive, its physical derivative and the two square estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}

def HasLine (e : ExpChart G L) (S : Action G (Hilbert μ)) (X : L) (x y : Hilbert μ) :=
  HasDerivAt (fun t : ℝ => S.T (e.exp (t • X)) x) y 0

structure ReturnWindow (e : ExpChart G L) (S : Action G (Hilbert μ)) (X : L)
    (a s : ℝ) (x : Hilbert μ) (p d : ℕ → Hilbert μ) : Prop where
  velocity : PolyMoments μ x
  derivative : ∀ n : ℕ, HasLine e S X (p n) (d n)
  primitive : Squares (fun n => ((2^n:ℝ)^s)⁻¹ • p n)
  residual : Squares (fun n => (2^n:ℝ)^(a-s) • (x - d n))

namespace HasLine

theorem velocity {G : Type*} [Group G] [MetricSpace G] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} (h : HasLine e S X x y) : Velocity e S X (fun g => S.T g x) y := by
  intro g
  simp only [S.mul]
  exact (S.T g).hasFDerivAt.comp_hasDerivAt (0:ℝ) h

theorem zero : HasLine e S X 0 0 := by
  simp only [HasLine,map_zero]
  exact hasDerivAt_const _ _

theorem add (h : HasLine e S X x y) (k : HasLine e S X z w) :
    HasLine e S X (x+z) (y+w) := by
  simp only [HasLine,map_add]
  exact HasDerivAt.fun_add h k

theorem sub (h : HasLine e S X x y) (k : HasLine e S X z w) :
    HasLine e S X (x-z) (y-w) := by
  simp only [HasLine,map_sub]
  exact HasDerivAt.fun_sub h k

theorem sum {ι : Type*} {u v : ι → Hilbert μ} (s : Finset ι)
    (h : ∀ i ∈ s, HasLine e S X (u i) (v i)) :
    HasLine e S X (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end HasLine

namespace ReturnWindow

theorem all (h : ReturnWindow e S X a s x p d) (n : ℕ) : All (p n) := by
  have he := (h.primitive.all n).smul ((2^n:ℝ)^s)
  rwa [smul_inv_smul₀ (by positivity : (2^n:ℝ)^s ≠ 0)] at he

theorem diff (h : ReturnWindow e S X a s x p d) (n : ℕ) : All (d n) := by
  have he := (h.residual.all n).smul (((2^n:ℝ)^(a-s))⁻¹)
  rw [inv_smul_smul₀ (by positivity : (2^n:ℝ)^(a-s) ≠ 0)] at he
  simpa only [sub_sub_cancel] using (show All x from h.velocity.all).sub he

end ReturnWindow

end QINilpotent.PaperI.Areas
