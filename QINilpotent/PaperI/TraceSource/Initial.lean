module

public import QINilpotent.PaperI.TraceSource.List

/-! An ordinary or shorter letter, and a doubled derived letter, both preserve the initial bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}

variable {V κ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    (F : Geometry.Free.Model V E.n) (v : Basis κ ℝ V) (x : κ → L)
variable (tr : E.Run F v x) {σ : DyadicLaw F.G} {a : κ → ℝ}
    (b : Letters σ F.e (fun j => F.i (v j)) a)

def admissible (Z : L) (a : ℝ) := Z ∈ E.N ∧ (a ≤ 1 ∨ (a ≤ 2 ∧ Z ∈ derived e E.N))

theorem admissible_ray (h : E.admissible Z r) (ht : 0 ≤ t) (p : PowerOn E.D (costs E.u l) t) :
    ∃ s, r*s ≤ t ∧ RayPower e (costs E.u l) Z s := by
  rcases h with ⟨hZ,h|⟨h,hh⟩⟩
  · exact ⟨t,mul_le_of_le_one_left ht h,p.ray E.inner hZ ht⟩
  exact ⟨t/2,by nlinarith,power_derived E.C E.inner hh ht p⟩

variable (ha : ∀ j, E.admissible (x j) (a j))

include b ha
theorem run_full : Boxes μ σ 1 tr.R.f := by
  refine tr.toSystem.box F.H v b zero_le_one fun l j => ?_
  obtain ⟨u,hu,hr⟩ := E.admissible_ray (ha j) zero_le_one (E.raw_group l)
  exact ⟨u,hu,(power_on_letter E.C F v x E.bound (w := costs E.u l) j).mpr hr⟩

theorem run_measured [Fintype ι] :
    Measured σ tr.R (Coordinates.frame f) (fee f 1) := by
  intro i
  rw [fee_one]
  refine tr.toSystem.row_box F.H v b _ fun j => ?_
  obtain ⟨u,hu,hr⟩ := E.admissible_ray (ha j)
    (show 0 ≤ (f.w i:ℝ) from Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1]))
    (E.powers.ordinary i)
  exact ⟨u,hu,(power_on_letter E.C F v x E.bound (w := costs E.u (reading f i)) j).mpr hr⟩

theorem run_regular (ht : 0 ≤ t) (h : prices T E.D (costs E.u) t) :
    OnBox σ tr.R (radical T).dualAnnihilator t :=
  E.run_box F v x tr b (fun l hl j => E.admissible_ray (ha j) ht (h l hl))

end Source

end QINilpotent.PaperI.Traces
