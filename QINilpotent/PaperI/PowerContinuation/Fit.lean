module

public import QINilpotent.PaperI.PowerContinuation.Compare

/-! Supplying the expansion estimates on the first list and on any subsequent list. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {x : ι → U} {w : ι → ℚ} [Fintype κ] {f : Flag.Frame t κ}
    {B : Submodule ℝ U} {θ φ γ ε : ℝ}
variable (h : Marks f x w) (hθ : 0 < θ) (hg : γ ∈ Ico (0:ℝ) 1)
    (margin : (2+γ)*cap θ < 3) (off : TwoSlow t B)
variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Dual ℝ U → G → Hilbert μ} {X : ι → L}

def Improved (e : ExpChart G L) (X : ι → L) (u : Dual ℝ U → G → Hilbert μ)
    (B : Submodule ℝ U) (γ : ℝ) : Prop :=
  ∀ l ∈ B.dualAnnihilator, ∀ j, RayPower e (fun g p => size p (u l g)) (X j) γ

theorem initial_fit (raw : RawRows e X u) (imp : Improved e X u B γ) :
    (initialExpansion h hθ hg margin off).Fits e X u := by
  intro n j
  have ht := one_le_travel hθ.le (h.bounds j).1
  have hu := travel_le hθ.le (h.bounds j).2
  have hp : 0 < travel θ (w j) := by linarith
  cases n with
  | inl k =>
    exact (raw (f.e.coord k) j).raise ((one_le_div hp).mpr hu)
  | inr k =>
    have H : (f.e.coord k).comp (outside B) ∈ B.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun y hy => by
        rw [LinearMap.comp_apply,outside_kill hy,map_zero]
    exact (imp _ H j).raise ((le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hu hg.1))

theorem later_fit (th : θ ∈ Ioc (0:ℝ) 1) (ph : φ ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    (small : 4*ε < φ) (le : θ ≤ φ) (close : φ ≤ θ+ε) (eff : Effective e X u f w θ) :
    (laterExpansion h ph he small).Fits e X u :=
  fun k j => (eff k j).raise (ray_step ph th le close (f.bounds k) (h.bounds j))

end QINilpotent.PaperI.Powers
