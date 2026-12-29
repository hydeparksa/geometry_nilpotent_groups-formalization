module

public import QINilpotent.PaperII.Entire.Line

/-! Paper II, Lemma mult:complex. A horizontal increment in
a spanning direction is independent of the base point. Thus every
left translation changes the projected map by a constant, first on
these lines and then everywhere by generation. -/
@[expose] public section
namespace QINilpotent.PaperII.EntirePlane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open Phase

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0}
    {J : V →L[ℝ] V} {T : ℂ →L[ℝ] V} {x y : G} {u : G → V}
    {v : V} {S : Set V}

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G] in
theorem increments (H : Stratified e D i c) (a : LipschitzWith k u)
    (w : Submodule.span ℝ S = ⊤) (d : ∀ v ∈ S, Straight e i u v) (y x : G) :
    u (y * x) - u x = u y - u 1 := by
  let f (z) := u (y*z) - u z
  have b : Continuous f :=
    (a.continuous.comp (continuous_const.mul continuous_id)).sub a.continuous
  have z (v) : inLie e (periods f) (i v) := by
    have m : v ∈ Submodule.span ℝ S := w.symm ▸ Submodule.mem_top
    induction m using Submodule.span_induction with
    | mem v h =>
      intro t g
      change u (y * (g * _)) - u (g * _) = u (y*g) - u g
      rw [← mul_assoc,sub_eq_sub_iff_sub_eq_sub,d v h,d v h,(d v h).compare H a (y*g) g]
    | zero =>
      intro t
      rw [map_zero,smul_zero,e.zero]
      exact (periods f).one_mem
    | add v u _ _ h g => rw [map_add]; exact h.add g (periods_closed b)
    | smul t v _ h => rw [map_smul]; exact h.smul _
  have j (v : V) : e.exp (i v) ∈ periods f := by simpa only [one_smul] using z v 1
  have g : f x = f 1 := H.generates.constant (fun v => j v) _
  simpa only [f,mul_one] using g

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem affine (H : Stratified e D i c) (a : LipschitzWith k B) (b : LipschitzWith l B.symm)
    (w : Submodule.span ℝ S = ⊤) (d : ∀ v ∈ S, Straight e i (H.horizontal.p ∘ B) v) :
    gradedAffine D B := by
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  apply Energy.affine_of_translations H a b
  intro y
  let z := B y * (B 1)⁻¹
  have p (g) : H.horizontal.p (B (y*g)) = H.horizontal.p (z * B g) := by
    rw [H.horizontal.add,show z = B y * (B 1)⁻¹ from rfl,H.horizontal.add,H.horizontal.inv,
      ← sub_eq_add_neg,← sub_eq_iff_eq_add]
    exact increments H (u.comp a) w d y g
  have e := H.map_unique (a.comp (isometry_mul_left y).lipschitzWith)
    ((isometry_mul_left z).lipschitzWith.comp a) (by simp [z]) p
  refine ⟨z,fun x => ?_⟩
  simpa only [PaperII.shift,Function.comp_apply,Equiv.apply_symm_apply] using congrFun e (B.symm x)

theorem mult_complex (H : Stratified e D i c) (a : LipschitzWith k B) (b : LipschitzWith l B.symm)
    (w : Submodule.span ℝ S = ⊤)
    (d : ∀ v ∈ S, ∃ (T : ℂ →L[ℝ] V) (J : V →L[ℝ] V),
      T 1 = v ∧ Function.Injective T ∧ Flat e i T ∧
        (∀ z, J (J z) = -z) ∧ Rotates H μ B T J) : gradedAffine D B := by
  apply affine H a b w
  intro v m
  obtain ⟨T,J,rfl,h,p,j,t⟩ := d v m
  exact t.straight p h j a b

end QINilpotent.PaperII.EntirePlane
