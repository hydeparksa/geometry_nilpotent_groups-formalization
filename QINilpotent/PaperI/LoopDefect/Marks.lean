module

public import QINilpotent.PaperI.LoopWeighted.Box
public import QINilpotent.PaperI.PowerList.Boxes

/-! The first marking is a sum of the dilated generator coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable {V τ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype τ] (v : Basis τ ℝ V) {m : τ → U} {a : τ → ℝ} {σ : DyadicLaw G}
    (l : Letters σ e (fun j => i (v j)) a)

structure Marking (R : Potential S T) (_e : ExpChart G L) (w : τ → L) (m : τ → U) : Prop where
  add : ∀ g h, R.x (g*h) = R.x g + R.x h
  line : ∀ j, ∀ t : ℝ, R.x (_e.exp (t • w j)) = t • m j

omit [Fintype τ] in
theorem coord_mul (j : τ) (g y : G) :
    coord H v j (g*y) = coord H v j g + coord H v j y := by
  have he := H.first_product (e.exp.symm g) (e.exp.symm y)
  simp only [ExpChart.product,e.exp.apply_symm_apply] at he
  rw [coord,he,map_add]
  rfl

omit [FiniteDimensional ℝ L] [Fintype τ] in
theorem coord_step (j k : τ) (t : ℝ) :
    coord H v j (e.exp (t • i (v k))) = t * (v.coord j (v k)) := by
  rw [coord,e.exp.symm_apply_apply,map_smul,H.first_incl,map_smul,smul_eq_mul]

variable (k : Marking R e (fun j => i (v j)) m)

include H l k in
theorem Marking.scaled (n : ℕ) (g : G) :
    R.x (σ.act n g) = ∑ j, ((2^n:ℝ)^(a j) * coord H v j g) • m j := by
  classical
  have hz : R.x 1 = 0 := by
    have hh := k.add 1 1
    rw [one_mul] at hh
    exact (add_left_cancel ((add_zero _).trans hh)).symm
  refine travel_induction H v (P := fun y => R.x (σ.act n y) =
    ∑ j, ((2^n:ℝ)^(a j) * coord H v j y) • m j) ?_ ?_ g
  · rw [map_one,hz]
    have he (j : τ) : coord H v j 1 = 0 := by
      have hh := coord_mul H v j 1 1
      rw [one_mul] at hh
      exact (add_left_cancel ((add_zero _).trans hh)).symm
    simp [he]
  intro y hy j t
  rw [map_mul,k.add,hy,l.exp,k.line,zpow_natCast]
  simp only [coord_mul H v,coord_step H v,mul_add,add_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro j' _ hn
    simp [hn]
  · simp

end QINilpotent.PaperI.Loops
