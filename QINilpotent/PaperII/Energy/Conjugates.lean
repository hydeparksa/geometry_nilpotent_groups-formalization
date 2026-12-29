module

public import QINilpotent.PaperII.Degree.Orientation
public import QINilpotent.PaperII.Minimal.Affinity
public import QINilpotent.PaperII.Shared.LayerInduction

/-! The global step of red:energy. Suppose degree-one maps of bounded
horizontal displacement are left translations. When left and right
translation agree after projection, the conjugate translation has
bounded horizontal displacement. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}

def boundedRigidity (μ : Measure G) (P : Horizontal e D V) : Prop :=
  ∀ (U : G ≃ G) (k l : ℝ≥0), LipschitzWith k U → LipschitzWith l U.symm →
    hasDegree μ e D U 1 → (∃ R : ℝ, ∀ x, ‖P.p (U x) - P.p x‖ ≤ R) →
    ∃ z, ∀ x, U x = z * x

def transfer (B : G ≃ G) (y : G) : G ≃ G :=
  B.symm.trans ((Equiv.mulLeft y).trans B)

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsTopologicalGroup G] in
theorem transfer_lip (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (y : G) :
    LipschitzWith (K * (1 * J)) (transfer B y) ∧
    LipschitzWith (K * (1 * J)) (transfer B y).symm :=
  ⟨hf.comp ((isometry_mul_left y).lipschitzWith.comp hi),
    hf.comp ((isometry_mul_left y⁻¹).lipschitzWith.comp hi)⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem transfer_bound (hf : LipschitzWith K B) (y : G)
    (hy : ∀ x, swapFactor x y ∈ periods (H.horizontal.p ∘ B)) :
    ∃ R : ℝ, ∀ x, ‖H.horizontal.p (transfer B y x) - H.horizontal.p x‖ ≤ R := by
  obtain ⟨C,hC⟩ := H.horizontal.proj_lip
  refine ⟨↑(C*K) * dist y 1,?_⟩
  intro u
  obtain ⟨x,rfl⟩ := B.surjective u
  have eq : H.horizontal.p (B (y*x)) = H.horizontal.p (B (x*y)) := by
    simpa only [swapFactor,mul_inv_cancel_left,Function.comp_apply] using hy x (x*y)
  have he : transfer B y (B x) = B (y*x) := by simp [transfer]
  have d := (hC.comp hf).dist_le_mul (x*y) (x*1)
  rw [dist_mul_left,mul_one] at d
  rw [he,eq,← dist_eq_norm]
  exact d

theorem transfer_translation (rigid : boundedRigidity μ H.horizontal)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (y : G)
    (hy : ∀ x, swapFactor x y ∈ periods (H.horizontal.p ∘ B)) :
    ∃ z, ∀ x, shift B y x = z * x := by
  obtain ⟨p,q⟩ := transfer_lip hf hi y
  exact rigid (transfer B y) _ _ p q (shift_degree H μ hf hi y) (transfer_bound H hf y hy)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem vertical_period {j : ℕ} (hj : 2 ≤ j) (hf : LipschitzWith K B)
    {y : G} (hs : powerScale D j y) (hy : ∀ x, swapFactor x y ∈ periods (H.horizontal.p ∘ B))
    (h : ∃ z, ∀ x, shift B y x = z * x) :
    y ∈ periods (H.horizontal.p ∘ B) := by
  obtain ⟨z,hz⟩ := h
  have eq (x : G) : displacement H.horizontal B y x = H.horizontal.p z := by
    rw [displacement,hz,H.horizontal.add,add_sub_cancel_right]
  have cp : (⊤ : Subgroup G) ≤ periods (fun x =>
      ContinuousLinearMap.id ℝ V (displacement H.horizontal B y x)) :=
    fun _ _ x => by simp only [eq]
  intro x
  have e := projection_zero H.horizontal (N := ⊤) (fun _ _ _ => Subgroup.mem_top _)
    (Subgroup.mem_top y) hf hj hs _ cp (B x)
  have left : H.horizontal.p (B (y*x)) = H.horizontal.p (B x) := by
    simpa only [ContinuousLinearMap.id_apply,displacement,shift,Equiv.symm_apply_apply,
      sub_eq_zero] using e
  have s := hy x (x*y)
  simpa only [swapFactor,mul_inv_cancel_left,Function.comp_apply,left] using s.symm

end QINilpotent.PaperII.Energy
