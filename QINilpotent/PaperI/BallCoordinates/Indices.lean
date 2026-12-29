module

public import QINilpotent.PaperI.BallCoordinates.Short

/-! Changing a dyadic scale by a fixed number of steps. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}
variable {I : Type*} {l : Filter I} {n : I → ℕ} {u : I → G}

omit [FiniteDimensional ℝ L] in
theorem normal_add (k r : ℕ) (g : G) : P.normal (k+r) g = P.dil (dy k) (P.normal r g) := by
  rw [normal,normal,P.dil_dil,dy_eq,dy_eq,dy_eq,pow_add]

omit [FiniteDimensional ℝ L] in
theorem normal_sub {k r : ℕ} (h : k ≤ r) (g : G) :
    P.normal (r-k) g = P.dil (radius k) (P.normal r g) := by
  have he : P.normal r g = P.dil (dy k) (P.normal (r-k) g) := by
    rw [← P.normal_add,Nat.add_sub_of_le h]
  rw [he,dy,P.cancel (radius_pos _).ne']

theorem tendsto_sub (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => P.normal (n i - k) (u i)) l (𝓝 0) := by
  have h := ((P.dil (radius k)).continuous_of_finiteDimensional.tendsto 0).comp hu
  rw [map_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with i hi
  exact (P.normal_sub hi (u i)).symm

theorem index_sub (hn : Tendsto n l atTop) (k : ℕ) : Tendsto (fun i => n i - k) l atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [hn.eventually (eventually_ge_atTop (r+k))] with i hi
  exact Nat.le_sub_of_add_le hi

theorem large_power (k : ℕ) : ∃ j : ℕ, k ≤ 2^j :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (eventually_ge_atTop k)).exists

end Split

end QINilpotent.PaperI.Scaling
