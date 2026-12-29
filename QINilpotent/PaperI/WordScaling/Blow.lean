module

public import QINilpotent.PaperI.WordScaling.Arc

/-! Exact normalisation of the lifted endpoint at an ordinary scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {f : G → V} (hf : LipschitzWith K f) {r : ℝ} (hr : 0 < r)

noncomputable def normalFirst (D : Dilations G) (r : ℝ) (f : G → V) (x : G) : V :=
  r • f (D.δ r⁻¹ x)

include hf hr

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [FiniteDimensional ℝ V] in
theorem normal_lip (D : Dilations G) : LipschitzWith K (normalFirst D r f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [normalFirst,normalFirst,dist_smul₀,Real.norm_of_nonneg hr.le]
  apply (mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) hr.le).trans_eq
  rw [D.scale (inv_pos.mpr hr),mul_left_comm,mul_inv_cancel_left₀ hr.ne']

theorem normal_travel (w : List V) :
    travel H (normalFirst D r f) w =
      D.δ r (travel H f (w.map (fun v => r⁻¹ • v))) := by
  induction w with
  | nil => simp [travel]
  | cons v w ih =>
    let z := w.map (fun v => r⁻¹ • v)
    let a := path H.horizontal (wordPoint H z) (r⁻¹ • v)
    obtain ⟨_,hl⟩ := path_lip H.horizontal (wordPoint H z) (r⁻¹ • v)
    have he : normalFirst D r f ∘ path H.horizontal (wordPoint H w) v =
        (fun t => r • (f ∘ a) t) := by
      funext t
      simp only [Function.comp_apply,normalFirst,path,a,z,word_scale H (inv_pos.mpr hr),map_mul]
      rw [show D.δ r⁻¹ (H.horizontal.lift (t • v)) = H.horizontal.lift (r⁻¹ • t • v)
        from H.scale (inv_pos.mpr hr) _,smul_comm r⁻¹ t v]
    rw [travel,ih,he,List.map_cons,travel,map_mul,arc_smul H (hf.comp hl) hr]

end QINilpotent.PaperI.Geometry
