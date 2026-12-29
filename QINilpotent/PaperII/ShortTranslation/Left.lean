module

public import QINilpotent.PaperII.ShortTranslation.Bound

/-! An affine map with bounded horizontal displacement is a left translation. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0}

theorem translation {U : G ≃ G} (hf : LipschitzWith K U) (hi : LipschitzWith J U.symm)
    (h : TwoBound H U) (aff : gradedAffine D U) (g : G) : U g = U 1 * g := by
  obtain ⟨a,p⟩ := (H.affine_iff hf hi).mp aff
  obtain ⟨C,c⟩ := h.first H
  have aid (v : V) : a v = v := by
    refine sub_eq_zero.mp (bounded_slope (w := H.horizontal.p (U 1)) (C := C) fun t => ?_)
    have k := c (e.exp (H.horizontal.incl (t • v)))
    rwa [p,H.horizontal.proj,map_smul,add_sub_assoc,← smul_sub] at k
  exact congrFun (H.map_unique hf (isometry_mul_left (U 1)).lipschitzWith
    (mul_one _).symm (fun x => by rw [p,aid,H.horizontal.add])) g

def leftSet (B : G ≃ G) : Subgroup G where
  carrier := {u | ∀ x, B (u*x) = u*B x}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy g
    rw [mul_assoc,hx,hy,mul_assoc]
  inv_mem' := by
    intro x hx g
    rw [eq_inv_mul_iff_mul_eq,← hx,mul_inv_cancel_left]

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem left_closed (hf : LipschitzWith K B) : IsClosed (leftSet B : Set G) := by
  change IsClosed {u | ∀ x, B (u*x) = u*B x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (hf.continuous.comp (continuous_id.mul continuous_const)) (continuous_id.mul continuous_const)

end QINilpotent.PaperII.Short
