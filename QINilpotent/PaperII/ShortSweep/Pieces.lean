module

public import QINilpotent.PaperII.ShortSweep.Span

/-! Select a level successively for a finite set of allowed readings. Signed contribution is preserved at every step. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G]
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : G → E}
    (h : AreaMap H μ F s) (a : LocallyLipschitz g)
    {B : V → Submodule ℝ E} {f : E →L[ℝ] ℝ}

def allowed (B : V → Submodule ℝ E) : Set (E →L[ℝ] ℝ) :=
  {f | ∃ v, v ≠ 0 ∧ ∀ z ∈ B v, f z = 0}

def condition (H : Stratified e D i c) (μ : Measure G) (F : G → G)
    (s : Set G) (g : G → E) (B : V → Submodule ℝ E) :=
  ∀ v, ∀ᵐ z ∂μ, z ∈ s → diff e i g z (H.cofactorField F v z) ∈ B v

omit [IsIsometricSMul G G] [IsHaarMeasure μ] [SecondCountableTopology G] [BorelSpace G]
  [LocallyCompactSpace G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem restrict {A : Set G} (t : A ⊆ s) (m : MeasurableSet A) : AreaMap H μ F s → AreaMap H μ F A :=
  fun p => ⟨p.lip,p.growth,m,p.regular.mono fun _ q x => q (t x)⟩

include h a in
theorem select (w : Law H μ F s) (c : Contributes μ e D F s) (k : LipschitzWith K F)
    (b : ∀ x, ‖g x‖ ≤ C) (y : Irreducible B) (d : condition H μ F s g B)
    (t : f ∈ allowed B) :
    ∃ U ⊆ s, Law H μ F U ∧ Contributes μ e D F U ∧
      ∀ x ∈ U, ∀ z ∈ U, f (g x) = f (g z) := by
  obtain ⟨v,n,j⟩ := t
  obtain ⟨A,u⟩ := Sweep.spanning y n j
  obtain ⟨U,r,l,p,m,s₀⟩ := track A.l h a w c k b A.analytic u A.smooth (fun z =>
    (d (A.v z)).mono fun _ q x => A.allowed z _ (q x))
  refine ⟨U,r,l,p,fun x hx z hz => ?_⟩
  have eq := (s₀ x hx 0).trans (s₀ z hz 0).symm
  rwa [A.reading] at eq

include h a in
theorem finite (w : Law H μ F s) (c : Contributes μ e D F s) (k : LipschitzWith K F)
    (b : ∀ x, ‖g x‖ ≤ C) (y : Irreducible B) (d : condition H μ F s g B)
    {T : Finset (E →L[ℝ] ℝ)} (t : ↑T ⊆ allowed B) :
    ∃ U ⊆ s, Law H μ F U ∧ Contributes μ e D F U ∧
      ∀ x ∈ U, ∀ z ∈ U, ∀ f ∈ T, f (g x) = f (g z) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨s,subset_rfl,w,c,by simp⟩
  | @insert f T _ ih =>
    obtain ⟨U,r,m,n,e⟩ := ih (fun _ q => t (Finset.mem_insert_of_mem q))
    obtain ⟨A,s₀,u,p,j⟩ := select (restrict r m.measurable h) a m n k b y
      (fun v => (d v).mono fun _ q l => q (r l)) (t (Finset.mem_insert_self _ _))
    refine ⟨A,s₀.trans r,u,p,fun x hx z hz f m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl | d
    · exact j x hx z hz
    · exact e x (s₀ hx) z (s₀ hz) _ d

end QINilpotent.PaperII.ShortDirectional
