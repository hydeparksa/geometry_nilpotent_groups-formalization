module

public import QINilpotent.PaperI.EstimateRockland.Vectors
public import QINilpotent.PaperII.Carnot.Generation

/-! The derived action on smooth vectors is skew for the real part of
the Hermitian product. In a nontrivial irreducible representation it
has no common kernel on a generating first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

namespace Unitary
attribute [local instance] InnerProductSpace.complexToReal
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : Unitary G E)
    (law : smoothLaw e)

theorem skew {ι : Type*} (X : ι → L) :
    Operator.Skew (innerₗ (π.vectors e)) (fun j => π.derived law (X j)) where
  symm x y := real_inner_comm y x
  pos x := real_inner_self_nonneg (x := x)
  anti j x y := by
    have d := HasDerivAt.inner ℝ (π.line_derivative law (X j) x)
      (π.line_derivative law (X j) y)
    have h (g : G) : inner ℝ (π.act g x.val) (π.act g y.val) = inner ℝ x.val y.val := by
      change RCLike.re (inner ℂ (π.act g x.val) (π.act g y.val)) =
        RCLike.re (inner ℂ x.val y.val)
      rw [(π.act g).inner_map_map]
    simp only [h,zero_smul,e.zero,π.one] at d
    exact eq_neg_of_add_eq_zero_right (d.unique (hasDerivAt_const _ _))

theorem definite (x : π.vectors e) (h : innerₗ (π.vectors e) x x = 0) : x = 0 :=
  real_inner_self_nonpos.mp h.le

theorem fixed_of_zero {v : L} {x : π.vectors e} (h : π.derived law v x = 0) :
    π.act (e.exp v) x.val = x.val := by
  have hx : field e v (fun y => π.act y x.val) 1 = 0 := congrArg Subtype.val h
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => π.act (e.exp (s • v)) x.val) 0 t := by
    have d := field_line law (π.orbit_smooth x) 1 v t
    simp only [one_mul] at d
    rw [← π.orbit_derivative law v x,hx,map_zero] at d
    exact d
  have eq := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa only [one_smul,zero_smul,e.zero,π.one] using eq

variable [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ} {ι : Type*}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G}

theorem joint (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (hi : π.Irreducible) (hn : π.NontrivialAction) (x : π.vectors e)
    (h : ∀ j, π.derived H.central.smooth (i (v j)) x = 0) : x = 0 := by
  let T := (gradient e (fun g => π.act g x.val) 1).toLinearMap.comp i
  have ht : T = 0 := v.ext fun j => congrArg Subtype.val (h j)
  have gen : π.stabiliser x.val = ⊤ := by
    apply H.generate_of_contains
    intro w
    apply π.fixed_of_zero H.central.smooth (x := x)
    exact Subtype.ext (LinearMap.congr_fun ht w)
  apply Subtype.ext
  exact π.fixed_zero hi hn (fun g => show g ∈ π.stabiliser x.val from gen.symm ▸ Subgroup.mem_top g)

end Unitary

end QINilpotent.PaperI.Estimates
