module

public import QINilpotent.PaperI.ConeIncrements.Split

/-! If the derivatives in all horizontal directions are constant on the normal cosets, the corresponding relative coordinate is constant there too. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII Filter Topology NNReal Metric

variable {G W : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Dilations G} {B : G → G}
    {p : G → W} {k : ℕ}
    [IsIsometricSMul G G] [LocallyCompactSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {c : ℕ} [FiniteDimensional ℝ L]
    (H : Stratified e D i c) {E : Submodule ℝ V}

omit [MetricSpace G] [NormedAddCommGroup W] [NormedSpace ℝ W] [IsIsometricSMul G G] [LocallyCompactSpace G]
  [IsTopologicalGroup G] in
theorem left_of_periods {I : Subgroup G} [I.Normal] {f : G → W}
    (h : I ≤ periods f) {y : G} (hy : y ∈ I) (x : G) : f (y*x) = f x := by
  have m : x⁻¹*y*x ∈ I := by simpa using Subgroup.Normal.conj_mem y hy x⁻¹
  simpa [mul_assoc] using h m x

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [FiniteDimensional ℝ L] in
theorem derivative_additive {P : Horizontal e D V} (gen : generates P)
    {I : Subgroup G} [I.Normal] {f : G → W} (cf : Continuous f) (one : f 1 = 0)
    (h : ∀ a, ∃ d, alongDeriv P f a d ∧ I ≤ periods d) : AdditiveOn I f := by
  intro y m x
  let g := fun u => f (y*u) - f u
  have cont : Continuous g := (cf.comp (continuous_const.mul continuous_id)).sub cf
  have zero (v : V) : alongDeriv P g v (fun _ => 0) := by
    obtain ⟨d,a,b⟩ := h v
    intro u s
    have q := (a (y*u) s).sub (a u s)
    simpa only [g,mul_assoc,left_of_periods b m,sub_self] using! q
  have d := constant_of_generation gen.top cont zero x
  simpa [g,one,sub_eq_iff_eq_add] using d

theorem propagate (b : Centred D B) (cp : Continuous p) (e0 : p 1 = 0)
    (scale : ∀ r : ℝ, 0 < r → ∀ y, p (D.δ r y) = (r^k) • p y)
    (h : ∀ a, ∃ d, alongDeriv H.horizontal (relativeCoord B p) a d ∧
      H.horizontal.I E ≤ periods d) :
    H.horizontal.I E ≤ periods (relativeCoord B p) := by
  let := H.horizontal.normal_I E
  have cont : Continuous (relativeCoord B p) :=
    cp.comp (continuous_id.inv.mul b.lip.choose_spec.continuous)
  have one : relativeCoord B p 1 = 0 := by simp [relativeCoord,b.one,e0]
  have add := derivative_additive H.generates cont one h
  have zero (y : G) (m : y ∈ H.horizontal.I E) : relativeCoord B p y = 0 := by
    obtain ⟨v,rfl⟩ := e.exp.surjective y
    have dir := H.ideal_line ((H.matches_ideal E v).mp m)
    simpa only [one_smul] using ideal_zero H.grading b cp e0 scale
      (H.horizontal.closed_I E) (H.horizontal.scale_I E) add dir 1
  intro y m x
  have q := add _ (Subgroup.Normal.conj_mem y m x) x
  rwa [inv_mul_cancel_right,zero _ (Subgroup.Normal.conj_mem y m x),zero_add] at q

end QINilpotent.PaperI.Cones
