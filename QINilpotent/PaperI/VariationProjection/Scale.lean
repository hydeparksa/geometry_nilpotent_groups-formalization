module

public import QINilpotent.PaperI.VariationLinear.Theorem

/-! The third layer in the moving target. Its normalisation makes just the triples of total weight two stationary. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℝ} {a b d : ℚ} {x y z : V}

def Realises (H : Stratified e D i c) (τ : Triple V Z) (q : L →ₗ[ℝ] Z) : Prop :=
  ∀ x y z, q (H.tensor.T x y z) = τ.T x y z

noncomputable def factor (r t : ℝ) : ℝ := r^3 * t^(1/2:ℝ)

theorem factor_pos (hr : 0 < r) (ht : 0 < t) : 0 < factor r t := by unfold factor; positivity

noncomputable def project (r t : ℝ) : L →ₗ[ℝ] Z :=
  (factor r t)⁻¹ • q.comp ((e.logHom e (boxAction f U r t) (U.cont _)).toLinearMap.comp (H.layer 2))

omit [FiniteDimensional ℝ V]

theorem project_triple (r t : ℝ) (x y z : V) :
    project U f q r t (H.tensor.T x y z) = (factor r t)⁻¹ •
      q (H.tensor.T (stretch f r t x) (stretch f r t y) (stretch f r t z)) := by
  rw [project,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    H.layer_eq (pure_mem H x y z),H.tensor_map (U.cont _) (U.lift (stretch f r t))]
  rfl

theorem project_layers (hq : Realises H τ q) (hr : 0 < r) (ht : 0 < t)
    (hx : x ∈ f.layer a) (hy : y ∈ f.layer b) (hz : z ∈ f.layer d) :
    project U f q r t (H.tensor.T x y z) =
      t^(((a+b+d:ℚ):ℝ)-2) • τ.T x y z := by
  have he : r^3 * t^(((a+b+d:ℚ):ℝ)-3/2) = factor r t * t^(((a+b+d:ℚ):ℝ)-2) := by
    rw [factor,mul_assoc,← Real.rpow_add ht]
    congr 2
    ring
  rw [project_triple,hq,stretch_layer f hx,stretch_layer f hy,stretch_layer f hz]
  simp only [map_smul,LinearMap.smul_apply]
  rw [smul_smul (side r t b),smul_smul (side r t d),
    show side r t d * (side r t b * side r t a) = side r t a * (side r t b * side r t d) by ring,
    side_triple ht,he,mul_smul,
    inv_smul_smul₀ (factor_pos hr ht).ne']

end QINilpotent.PaperI.Geometry.Variation
