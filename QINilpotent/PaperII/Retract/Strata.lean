module

public import QINilpotent.PaperII.Retract.Splitting

/-! Within each stratum the extremal eigenspace is precisely
the span of words in extremal letters. We state eigenvector identities
for the whole flow, avoiding an extra differentiation. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem projection_stratum (f : Exposes Y r S) (t : Torus (fullGroup H.horizontal) T)
    (n : ℕ) :
    (stratum e i n).map (extend H (faceSpace S).starProjection).toLinearMap =
      stratum e (i.comp (faceSpace S).subtype) n := by
  have l := extend_lift H (projection_limit f t.toCommuting)
  exact map_stratum (e:=e) (d:=e) _ (faceSpace S).orthogonalProjectionOnto.toLinearMap
    (fun x => ⟨x.val,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩)
    l.first (l.bracket H) n

theorem extremal (f : Exposes Y r S) (t : Torus (fullGroup H.horizontal) T) {x : L}
    (hx : x ∈ stratum e i n) : x ∈ stratum e (i.comp (faceSpace S).subtype) n ↔
      ∀ u : ℝ, extend H (flow Y.val u) x = Real.exp (u*r)^(n+1) • x := by
  constructor
  · intro a u
    rw [flow_on_leaf H (t.le Y.property) (fun _ m => f.eigen m) u (mem_algebraSpan a),
      H.weight hx (Real.exp_pos _)]
  · intro a
    have d := (((ContinuousLinearMap.apply ℝ L x).continuous.comp
      (extend_cont H)).tendsto _).comp (f.contract t.toCommuting)
    have fixed (u : ℝ) : extend H (flow (Y.val + (-r) • 1) u) x = x := by
      rw [flow_shift,extend_scalar H ((closed_full H).line (t.le Y.property) u) (Real.exp_pos _),
        mul_apply_eq_comp,a,map_smul,H.weight hx (Real.exp_pos _),mul_neg,Real.exp_neg,
        inv_pow,smul_inv_smul₀ (pow_ne_zero _ (Real.exp_ne_zero _))]
    rw [← projection_stratum f t]
    refine ⟨x,hx,tendsto_nhds_unique d ?_⟩
    change Tendsto (fun u => extend H (flow (Y.val + (-r) • 1) u) x) atTop (𝓝 x)
    simp only [fixed]
    exact tendsto_const_nhds

end QINilpotent.PaperII.Retract
