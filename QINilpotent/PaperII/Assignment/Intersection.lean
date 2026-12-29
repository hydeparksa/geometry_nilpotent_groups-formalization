module

public import QINilpotent.PaperII.Assignment.Comparison
public import QINilpotent.PaperII.Assignment.Transport
public import QINilpotent.PaperII.Carnot.Leaf

/-! Two assignments whose essential supports meet must agree. On the common
leaf the first differential identifies the image with a subset of the
source group. The second cuts out a closed subgroup containing this subset. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {E R : Submodule ℝ V}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}

theorem compare (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (inv : invariantAlong H.horizontal μ E S)
    (ha : ∀ᵐ y ∂μ, S y → ∃ a : V ≃ₗ[ℝ] V, blockAt H.horizontal B y a.toLinearMap ∧
        E.map a.toLinearMap = R)
    {U : G → Prop} {W : Submodule ℝ V} (inv' : invariantAlong H.horizontal μ E U)
    (hu : ∀ᵐ y ∂μ, U y → ∃ a : V ≃ₗ[ℝ] V, blockAt H.horizontal B y a.toLinearMap ∧
        E.map a.toLinearMap = W)
    {x : G} (hx : x ∈ essential μ S) (hx' : x ∈ essential μ U) : R ≤ W := by
  obtain ⟨a,A,hA,r,hk,ha⟩ := transport H.triangular hf hi inv ha hx
  obtain ⟨b,C,hC,w,_,hb⟩ := transport H.triangular hf hi inv' hu hx'
  let P := H.horizontal
  let M := P.H E
  let f (z : M) : M := ⟨_,ha z.val z.property⟩
  have lower (u v : M) : dist u v ≤ (↑(J * K : ℝ≥0) : ℝ) * dist (f u) (f v) := by
    have d := hi.dist_le_mul (B (x * u)) (B (x * v))
    rw [B.symm_apply_apply,B.symm_apply_apply,dist_mul_left] at d
    have t := hk.dist_le_mul (f u).val (f v).val
    dsimp only [f] at t
    rw [A.apply_symm_apply,A.apply_symm_apply,dist_mul_left] at t
    rw [NNReal.coe_mul,mul_assoc]
    exact d.trans (mul_le_mul_of_nonneg_left t J.coe_nonneg)
  let m := (A.trans C.symm).toMonoidHom.comp M.subtype
  have cm : Continuous m := hC.1.inv.comp (hA.1.cont.comp continuous_subtypeVal)
  have closed : IsClosed (M : Set G) := (Subgroup.closure _).isClosed_topologicalClosure
  have image (z : M) : f z ∈ M.comap m := by
    change C.symm (A (A.symm _)) ∈ M
    rw [A.apply_symm_apply]
    exact hb z.val z.property
  have : ConnectedSpace M := (H.leafChart E).exp.surjective.connectedSpace
    (H.leafChart E).exp.continuous
  have eq := subgroup_eq_top (H.leaf_invariant E).restrict (M.comap m)
    (closed.preimage cm) lower image
  rw [← r,← w]
  rintro _ ⟨v,hv,rfl⟩
  have mem : (⟨P.lift v,P.mem_H E hv⟩ : M) ∈ M.comap m := eq.symm ▸ Subgroup.mem_top _
  change C.symm (A (P.lift v)) ∈ M at mem
  rw [hA.2,inverse_lift (a := b) hC.2] at mem
  have proj := P.project_I E (leaf_le_normalLeaf _ mem)
  rw [Horizontal.lift,P.proj] at proj
  exact ⟨_,proj,b.apply_symm_apply _⟩

end QINilpotent.PaperII.Assignment
