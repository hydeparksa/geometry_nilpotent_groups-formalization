module

public import QINilpotent.PaperI.LoopComparison.Time

/-! Subtract the projected potential, test the two pure derivatives, and return to the spatial letter. -/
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
    {R : Potential S T}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable {σ : DyadicLaw G} {w d b u : ℝ} {f : Flag.Frame T ι}
    (z : Schedule b d u w)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {j : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ j n)
    (v : Basis Bool ℝ V)
    {x : Bool → U} {y : Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun b => j (v b)) x y T g k)
    (hx : x true ∈ T.first) (hy : x false = 0)
variable (letters : Letters σ e (fun b => j (v b)) (travel b))
    {P : G →* G} (π : Projection e (fun b => j (v b)) P) (B : Comparison π f σ d tr.R)
    (rt : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v false)) (1/2))
    (κ : ∀ l v', 1 - (f.w l:ℝ)/2 + w/2 < v' → RayPower e (k (f.e l)) (j (v false)) v')
    (ray : RayPower e (fun x p => size p (g (y false) x)) (j (v false)) w)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include z H tr hx hy letters π B rt κ ray hν

set_option maxHeartbeats 600000 in
theorem loop_high : High (Square μ) (ν.map e.exp.symm)
    (observe ν σ e u (tr.R.first.map (y false))) := by
  obtain ⟨_,_,t⟩ := letters.shrinks H v
  obtain ⟨_,terms⟩ := tr.terms
  have I : Letter e σ S (j (v true)) 1 := letters.letter tr.R.strong tr.R.P true
  have J : Letter e σ S (j (v false)) b := letters.letter tr.R.strong tr.R.P false
  have hi : (tr.B true).i ∈ T.first := (tr.marks true).symm ▸ hx
  have hj := (tr.marks false).trans hy
  have hs := relative_space π f t (stratifiedLaw H) hν B I (tr.equations true) H
    z.cost z.old (terms true) hi (passive_zero H v tr hi)
  have hz (g : G) : size 2 ((tr.R.second 0).field g) = 0 := by
    have hu : (tr.R.second 0).field g = 0 :=
      Lp.ext (((tr.R.second 0).ae g).trans ((passive_zero H v tr T.first.zero_mem g).trans
        (Lp.coeFn_zero _ _ _).symm))
    rw [hu,size_two,norm_zero]
  have hk (l v') (hv : 1 - (f.w l:ℝ)/2 + w/2 < v') :
      RayPower e (fun g p => size p ((tr.R.second (f.e l)).field g)) (j (v false)) v' := by
    simp_rw [tr.secondary]; exact κ l v' hv
  obtain ⟨h₁,h₂⟩ := time_tests z B.measured B.full J (tr.equations false) hj hk t
    (stratifiedLaw H) hν (terms false) (by intro l; rw [tr.rows]; exact rt l) hz
    (by rw [tr.rows]; exact ray) H
  have he := deleted π ν (stratifiedLaw H) J tr.R (b+u)
  have hm : High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (b+u) tr.R.third - observe ν σ e (b+u) (π.project tr.R).third) := by
    apply High.of_powers H (squareCosts μ) v
    rintro (_|_)
    · refine ⟨2,?_⟩
      rw [pow_two,mul_apply_eq_comp,map_sub,he,sub_zero]
      exact h₂
    exact ⟨1,by rw [pow_one]; exact hs⟩
  have hD := hm.derivative (squareCosts μ) H (j (v false))
  rw [map_sub,he,sub_zero] at hD
  simpa only [sub_sub_cancel] using hD.sub (squareCosts μ) h₁

theorem loop_return :
    RayPower e (fun x p => size p (g (y false) x)) (j (v true)) u := by
  have hh := loop_high z H v tr hx hy letters π B rt κ ray hν
  have old := (B.full.map (y false)).cost (tr.R.first.map (y false))
  have hr := tr.toSystem.power H v letters hν old z.positive_u (high_bounded hh) true z.target
  simpa only [travel,Bool.cond_true,div_one] using hr.1

end QINilpotent.PaperI.Loops
