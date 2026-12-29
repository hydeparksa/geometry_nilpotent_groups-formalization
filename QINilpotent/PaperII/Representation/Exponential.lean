module

public import QINilpotent.PaperII.Representation.Basic

/-! Differentiating a representation on each one-parameter subgroup.
The resulting action is the exponential of its infinitesimal generator. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    (ρ : Rep G W)

theorem Rep.flow_derivative (hg : ClosedGroup G) (x : X ∈ alg G) (s : ℝ) :
    HasDerivAt (fun t => ρ.act (flow X t)) (ρ.d X * ρ.act (flow X s)) s := by
  have d := (ρ.at_zero X).mul_const (ρ.act (flow X s))
  have e := HasDerivAt.comp_sub_const s s (show HasDerivAt
    (fun t => ρ.act (flow X t) * ρ.act (flow X s)) (ρ.d X * ρ.act (flow X s)) (s-s) by
      rw [sub_self]; exact d)
  apply e.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [← ρ.mul (hg.line x _) (hg.line x _),← flow_add,sub_add_cancel]

theorem Rep.line (hg : ClosedGroup G) (x : X ∈ alg G) (s : ℝ) :
    ρ.act (flow X s) = flow (ρ.d X) s := by
  let f (t : ℝ) := flow (ρ.d X) (-t) * ρ.act (flow X t)
  have d (t) : HasDerivAt f 0 t := by
    refine ((flow_reverse (ρ.d X) t).mul (ρ.flow_derivative hg x t)).congr_deriv ?_
    change -(flow (ρ.d X) (-t) * ρ.d X) * ρ.act (flow X t) +
      flow (ρ.d X) (-t) * (ρ.d X * ρ.act (flow X t)) = 0
    rw [neg_mul,mul_assoc,neg_add_cancel]
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0
  have h := congrArg (flow (ρ.d X) s * ·) e
  simpa only [f,neg_zero,flow_unit,ρ.one,← mul_assoc,flow_pair,one_mul,mul_one] using h

theorem Rep.exponential (hg : ClosedGroup G) (x : X ∈ alg G) :
    ρ.act (NormedSpace.exp X) = NormedSpace.exp (ρ.d X) := by
  rw [exp_as_flow,ρ.line hg x,← exp_as_flow]

theorem Rep.eigen (hg : ClosedGroup G) (x : X ∈ alg G) {v : W} {r : ℝ} (e : ρ.d X v = r • v)
    (s : ℝ) : ρ.act (flow X s) v = Real.exp (s*r) • v := by
  rw [ρ.line hg x,flow_eigen e]

theorem Rep.fixes (hg : ClosedGroup G) (x : X ∈ alg G) {v : W} (e : ρ.d X v = 0)
    (s : ℝ) : ρ.act (flow X s) v = v := by
  rw [ρ.eigen hg x (r := 0) (by rwa [zero_smul]),mul_zero,Real.exp_zero,one_smul]

theorem Rep.d_adj (X : V →L[ℝ] V) : ρ.d (X†) = (ρ.d X)† := by
  let L : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
    { toFun := fun A => A†
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r A => adj_smul r A
      cont := continuous_star }
  apply (ρ.at_zero (X†)).unique
  have d := L.hasFDerivAt.comp_hasDerivAt 0 (ρ.at_zero X)
  apply d.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_def,← adj_flow,ρ.adj]
  rfl

end QINilpotent.PaperII.Representation
