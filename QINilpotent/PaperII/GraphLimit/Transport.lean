module

public import QINilpotent.PaperII.GraphLimit.Compare

/-! If the reference frames agree on the common limit, the graph law
passes from one reference frame to the other on the whole leaf. -/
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

omit [FiniteDimensional ℝ E] in
theorem of_related (a : Visible J R L)
    (b : ∀ᵐ z ∂μ, Related J (joint R S) L (fderiv ℝ f z)) :
    Fixed μ J R S f L :=
  ⟨a,fun A m q => b.mono fun _ e => (implies q (q.lies S)).mp (e A m)⟩

theorem Fixed.change [BorelSpace E] [SFinite μ] (a : Fixed μ J R S g L)
    (b : Fixed μ J R S g M) (h : Fixed μ J R S f M)
    (p : PolarGroup J) (j : ClosedGroup J) (n : finrank ℝ E = finrank ℝ R)
    (r : WeakMinor.null μ g (finrank ℝ E) ≠ ⊤)
    (s : Supported J R (WeakMinor.null μ g (finrank ℝ E))) :
    Fixed μ J R S f L := by
  obtain ⟨A,m,l,q,e,t⟩ := ((mem j).and ((transverse j a.visible n).and
    ((transverse j b.visible n).and ((a.generic_eq b p j n r s).and
    (GenericFrame.compare (μ := μ) (l := fun _ => L) j (joint R S) measurable_const
      (measurable_fderiv ℝ f)))))).exists
  apply of_related a.visible
  filter_upwards [h.lies A m q,t] with z u w
  rw [e] at u
  exact w.mp ((implies l (l.lies S)).mpr u)

omit [MeasurableSpace E] in
theorem related_of_graph (j : ClosedGroup J) (h : ∀ᶠ A in generic J,
    Transverse R A L ∧ Lies (name R S A L) A M) : Related J (joint R S) L M := by
  obtain ⟨A,⟨p,q⟩,s⟩ := (h.and (decide_at j (joint R S) L M)).exists
  exact s.mp ((implies p (p.lies S)).mpr q)

end QINilpotent.PaperII.GraphLimit
