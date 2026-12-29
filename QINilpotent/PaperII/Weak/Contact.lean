module

public import QINilpotent.PaperII.Weak.Integration

/-! Paper II §2, red:minimal. Continuous solutions of the two equations
on horizontal lines give weak solutions in the formal module. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure FiniteType

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {R : Triple V Z} {u : G → V} {w : G → V →ₗ[ℝ] Z} {z : G → Z}
    (hu : Continuous u) (hw : ∀ a, Continuous (fun x => w x a)) (hz : Continuous z)

/-- The scalar coordinates are indexed by the real dual. -/
noncomputable def coordinates (hu : Continuous u) : Dual ℝ V →ₗ[ℝ] C(G, ℝ) where
  toFun l := ⟨l ∘ u,l.continuous_of_finiteDimensional.comp hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ]

noncomputable def components (e : ExpChart G L) :
    Components V Z (Functional e Set.univ) where
  u := (regular ρ e Set.univ).comp (coordinates hu)
  w := {
    toFun a := (regular ρ e Set.univ).comp (coordinates (hw a))
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro l
      simp only [LinearMap.comp_apply,LinearMap.add_apply,← map_add]
      apply congrArg (regular ρ e Set.univ)
      apply ContinuousMap.ext
      intro x
      exact (congrArg l (map_add (w x) a b)).trans (map_add l _ _)
    map_smul' := by
      intro c a
      apply LinearMap.ext
      intro l
      simp only [LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply,← map_smul]
      apply congrArg (regular ρ e Set.univ)
      apply ContinuousMap.ext
      intro x
      exact (congrArg l (map_smul (w x) c a)).trans (map_smul l _ _) }
  z := (regular ρ e Set.univ).comp (coordinates hz)

variable [IsTopologicalGroup G] [IsMulRightInvariant ρ] (law : smoothLaw e)

omit [FiniteDimensional ℝ V] in
theorem scalar_equation (v : V) {f : G → Z} (hf : Continuous f) (g : C(G, ℝ))
    (l : Dual ℝ Z) (h : alongDeriv P f v z) (eq : ∀ x, l (z x) = -g x) :
    horizontal law Set.univ P.incl v (regular ρ e Set.univ (coordinates hf l)) +
      regular ρ e Set.univ g = 0 := by
  rw [← eq_neg_iff_add_eq_zero,← map_neg]
  apply regular_derivative
  intro x t
  have der := (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt t (h x t)
  change HasDerivAt (fun s : ℝ => l (f (x * P.lift (s • v)))) (l (z (x * P.lift (t • v)))) t at der
  simp only [eq,Horizontal.lift,map_smul] at der
  exact der

theorem weak_equations (sys : HorizontalSystem P R u w z) :
    (components hu hw hz ρ e).solves R (horizontal law Set.univ P.incl) := by
  constructor
  · intro a v l
    exact scalar_equation ρ law v (hw a) (coordinates hu (l.comp (R.T a v))) l
      (sys.second a v) (fun _ => map_neg l _)
  · intro a l
    exact scalar_equation ρ law a hz (coordinates (hw a) l) l
      (sys.third a) (fun _ => map_neg l _)

variable [FiniteDimensional ℝ L]

include hw hz in
theorem contact_killed (T : Triangular e) (h : noCharacters R) (sys : HorizontalSystem P R u w z) :
    ∃ m, ∀ l, killed (horizontal law Set.univ P.incl) m
      (regular ρ e Set.univ (coordinates hu l)) := by
  obtain ⟨m,hm⟩ := contact_bound (M := Functional e Set.univ) h T.depth
  exact ⟨m,hm _ (central_horizontal law T _ P.incl) _ (weak_equations hu hw hz ρ law sys)⟩

end QINilpotent.PaperII.Weak
