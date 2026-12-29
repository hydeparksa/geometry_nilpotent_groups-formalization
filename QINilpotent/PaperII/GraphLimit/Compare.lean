module

public import QINilpotent.PaperII.GraphLimit.Linear

/-! Compare two graphs on the common first projection. Wherever the
graphs differ the projected top minors vanish. The orbit span then
forces agreement at generic projections. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L M : E →L[ℝ] V} {R S : Submodule ℝ V}
variable {D F : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}
    [MeasurableSpace E] {μ : Measure E}
    {f : E → V} {k : ℝ≥0} {d : ℕ} {u : Basis (Fin (d+1)) ℝ R}
variable {g : E → V} {N : E →L[ℝ] V}

structure Fixed (μ : Measure E) (J : Subgroup (V ≃ₗ[ℝ] V)) (R S : Submodule ℝ V)
    (f : E → V) (L : E →L[ℝ] V) : Prop where
  visible : Visible J R L
  lies : ∀ A ∈ MatrixGroup.principal J, Transverse R A L →
    ∀ᵐ z ∂μ, Lies (name R S A L) A (fderiv ℝ f z)

omit [FiniteDimensional ℝ E] in
theorem Fixed.transfer (h : Fixed μ J R S f L)
    (m : WeakMinor.null μ f 1 ≤ WeakMinor.null μ g 1) : Fixed μ J R S g L :=
  ⟨h.visible,fun _ a t => GraphLimit.transfer m (h.lies _ a t)⟩

theorem Fixed.related (a : Fixed μ J R S g L) (b : Fixed μ J R S g M)
    (p : PolarGroup J) (j : ClosedGroup J) (n : finrank ℝ E = finrank ℝ R)
    (r : WeakMinor.null μ g (finrank ℝ E) ≠ ⊤)
    (s : Supported J R (WeakMinor.null μ g (finrank ℝ E))) :
    Related J (joint R S) L M := by
  by_contra v
  apply r
  refine Tests.complete ?_ p s
  have t := ((mem j).and (transverse j a.visible n)).and
    ((transverse j b.visible n).and (decide_at j (joint R S) L M))
  apply dense_tests (GenericFrame.dense t)
  rintro A ⟨⟨m,l⟩,q,e⟩ β
  have w : name R S A M ≠ name R S A L :=
    fun z => v (e.mp ((iff_name l q).mpr z))
  apply mem_null.mpr
  filter_upwards [a.lies A m l,b.lies A m q] with z u h
  have y := GraphLimit.drop h u w
  rw [← n] at y
  exact small_rank y β

theorem Fixed.generic_eq (a : Fixed μ J R S g L) (b : Fixed μ J R S g M)
    (p : PolarGroup J) (j : ClosedGroup J) (n : finrank ℝ E = finrank ℝ R)
    (r : WeakMinor.null μ g (finrank ℝ E) ≠ ⊤)
    (s : Supported J R (WeakMinor.null μ g (finrank ℝ E))) :
    ∀ᶠ A in generic J, name R S A M = name R S A L := by
  have t := a.related b p j n r s
  filter_upwards [mem j,transverse j a.visible n,transverse j b.visible n]
    with A m l q using (iff_name l q).mp (t A m)

end QINilpotent.PaperII.GraphLimit
