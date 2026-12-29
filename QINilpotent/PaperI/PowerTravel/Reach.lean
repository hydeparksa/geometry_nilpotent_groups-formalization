module

public import QINilpotent.PaperI.PowerTravel.Steps

/-! The accessible subgroup contains the exponential of each generator. Stratification then gives the whole group. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}

theorem inv_steps_pow {n : ℕ} {x : G} (hx : x ∈ steps e w ^ n) : x⁻¹ ∈ steps e w ^ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx ⊢
    rw [show x = 1 from hx,inv_one]
    rfl
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    rw [mul_inv_rev,pow_succ']
    exact Set.mul_mem_mul (inv_steps hz) (ih hy)

def reachable (e : ExpChart G L) (w : ι → L) : Subgroup G where
  carrier := {x | ∃ n : ℕ, x ∈ steps e w ^ n}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨n+m,by rw [pow_add]; exact Set.mul_mem_mul hx hy⟩
  inv_mem' := by
    rintro x ⟨n,hx⟩
    exact ⟨n,inv_steps_pow hx⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem basis_first [Fintype ι] (v : Basis ι ℝ V) (i : V →ₗ[ℝ] L)
    (N : Submodule ℝ L) (hw : ∀ j, i (v j) ∈ N) (x : V) : i x ∈ N := by
  rw [← v.sum_repr x,_root_.map_sum]
  exact N.sum_mem fun j _ => by rw [map_smul]; exact N.smul_mem _ (hw j)

section
variable {A : Type*} [Group A] [MetricSpace A] [IsTopologicalGroup A]
    {a : ExpChart A L} [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L}
    {δ : Dilations A} {c : ℕ} (H : Stratified a δ i c)

include H in
theorem reach_top [Fintype ι] (v : Basis ι ℝ V) :
    reachable a (fun j => i (v j)) = ⊤ := by
  let N := a.directions (reachable a (fun j => i (v j)))
  have first := basis_first v i N (fun j => ExpChart.mem_directions _ _
    (steps_line a (fun k => i (v k)) j))
  exact ExpChart.top_of_directions H.smooth
    (H.eq_top first (fun t _ hy => ExpChart.ad_directions H.smooth (first t) hy))

end

end QINilpotent.PaperI.Powers
