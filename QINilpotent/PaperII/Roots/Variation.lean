module

public import QINilpotent.PaperII.Roots.Chamber

/-! First and second variations of the trace function on a compact
orbit. Only maximality along the particular admissible curve is used. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem second_nonpos {f g : ℝ → ℝ} {a : ℝ} (m : ∀ s, f s ≤ f 0)
    (d : ∀ s, HasDerivAt f (g s) s) (e : HasDerivAt g a 0) : a ≤ 0 := by
  have z := (show IsLocalMax f 0 from Eventually.of_forall m).hasDerivAt_eq_zero (d 0)
  by_contra! h
  have u := e.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  simp only [zero_add,z,sub_zero,smul_eq_mul] at u
  obtain ⟨b,hb,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp u
  obtain ⟨s,hs,r⟩ := exists_hasDerivAt_eq_slope f g (show 0 < b from hb)
    (continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)).continuousOn (fun x _ => d x)
  have p := pos_of_mul_pos_right (k hs) (inv_nonneg.mpr hs.1.le)
  rw [r] at p
  exact p.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m b)) (sub_nonneg.mpr hb.le))

noncomputable def height (B A : V →L[ℝ] V) := frob B (rot A B)

theorem height_cont (B : V →L[ℝ] V) : Continuous (height B) :=
  (frob B).continuous_of_finiteDimensional.comp (rot_cont B)

theorem height_trace (h : B† = B) (A : V →L[ℝ] V) :
    height B A = tr (B * (A * B * A†)) := by rw [height,frob_eq,h,rot_eq]

theorem height_turn (h : X† = -X) (A B : V →L[ℝ] V) (s : ℝ) :
    height B (flow X s * A) = frob B (turn X (rot A B) s) := by
  rw [height,rot_mul,rot_eq,adj_flow,h,turn,
    show flow (-X) s = flow X (-s) from by rw [flow,flow,smul_neg,neg_smul]]

theorem variation_deriv (X A B : V →L[ℝ] V) (s : ℝ) :
    HasDerivAt (fun t => frob A (turn X B t)) (frob A (br X (turn X B s))) s :=
  (frob A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (turn_deriv X B s)

theorem first_variation (m : ∀ s, frob A (turn X B s) ≤ frob A B) : frob A (br X B) = 0 := by
  have u : IsLocalMax (fun t => frob A (turn X B t)) 0 := by
    exact Eventually.of_forall fun s => by simpa only [turn_zero] using m s
  simpa only [turn_zero] using u.hasDerivAt_eq_zero (variation_deriv X A B 0)

theorem second_variation (h : X† = -X) (m : ∀ s, frob A (turn X B s) ≤ frob A B) :
    0 ≤ frob (br X A) (br X B) := by
  have e : HasDerivAt (fun t => frob A (br X (turn X B t))) (frob A (br X (br X B))) 0 := by
    have d := turn_deriv X B 0
    rw [turn_zero] at d
    exact ((frob A).comp (br X)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
  have q := second_nonpos (fun s => by simpa only [turn_zero] using m s)
    (variation_deriv X A B) e
  have l := frob_br (X†) A (br X B)
  rw [ContinuousLinearMap.adjoint_adjoint,h,map_neg br,LinearMap.neg_apply,map_neg frob,
    LinearMap.neg_apply] at l
  rwa [← l,neg_nonpos] at q

end QINilpotent.PaperII.Roots
