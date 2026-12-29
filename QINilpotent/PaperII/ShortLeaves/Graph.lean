module

public import QINilpotent.PaperII.ShortLeaves.Data

/-! The rank hypothesis removes every singular contribution to the cofactor. Graph coordinates apply on the remaining regular part. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]

    {F : G → G} {g : G → V}

def TestedPlanes (d : Loss.System J T W) {i : d.row 0 →ₗ[ℝ] L}
    (_ : Stratified e D i c) (μ : Measure G) (g : G → V) : Prop :=
  ∀ᵐ z ∂μ, ∃ b : V ≃ₗ[ℝ] V, b ∈ J ∧
    diff e i g z = b.toLinearMap.comp (d.row 0).subtype ∧
    (push (operator b) (d.row 0) ∈ orbit J (d.row 0) →
      Transverse (d.row 0) (push (operator b) (d.row 0)))

theorem TestedPlanes.transverse (p : TestedPlanes d H μ g)
    (l : LocallyLipschitz F) (z : LocallyLipschitz g)
    (t : ∀ x, proj d 0 (g x) = H.horizontal.p (F x))
    (rank : Rank J (d.row 0) e i) :
    ∀ᵐ x ∂μ, (ThinKernel e i (H.pansuBlock F x) → signed e D F x ≠ 0) ∧
      (Single J (d.row 0) → signed e D F x ≠ 0) ∧
      (signed e D F x ≠ 0 →
        ∃ v, d.plane v = LinearMap.range (diff e i g x)) := by
  filter_upwards [p,block H μ l z t,H.ae_pansu μ l] with x h b m
  obtain ⟨a,ha,eq,tr⟩ := h
  have r : LinearMap.range (diff e i g x) = push (operator a) (d.row 0) := by
    rw [eq,LinearMap.range_comp,Submodule.range_subtype]
    rfl
  have reg (h : push (operator a) (d.row 0) ∈ orbit J (d.row 0)) : signed e D F x ≠ 0 := by
    have q := tr h
    rw [← r] at q
    apply RowCriterion.regular H l m
    intro w
    obtain ⟨⟨_,v,rfl⟩,s⟩ := q.surjective w
    exact ⟨v,by rw [← b];exact s⟩
  have good (q : ThinKernel e i (H.pansuBlock F x)) : push (operator a) (d.row 0) ∈ orbit J (d.row 0) := by
    rw [← b,eq] at q
    exact rank a ha q
  refine ⟨fun q => reg (good q),fun h => reg (h a ha),fun h => ?_⟩
  have q := good (thin_of_regular l h)
  rw [r]
  exact (d.coordinates.mp ⟨q,tr q⟩).exists

theorem TestedPlanes.graph (p : TestedPlanes d H μ g)
    (l : LocallyLipschitz F) (z : LocallyLipschitz g)
    (t : ∀ x, proj d 0 (g x) = H.horizontal.p (F x))
    (rank : Rank J (d.row 0) e i) {a : ℝ} (n : a ≠ 0) (deg : Degree.hasDegree μ e D F a) :
    ∃ (s : Set G) (u : G → d.Parameters), Sheet H μ F s ∧
      (Single J (d.row 0) → ∀ᵐ x ∂μ, x ∈ s) ∧
      ∀ᵐ x ∂μ, x ∈ s → ∀ v, diff e i g x v =
        d.graph (u x) (H.pansuBlock F x v).val := by
  classical
  have h := p.transverse l z t rank
  obtain ⟨s,w⟩ := sheet l n deg (h.mono fun _ k => k.1)
  let r (x : G) := ∃ v, d.plane v = LinearMap.range (diff e i g x)
  let u := fun x => if q : r x then q.choose else 0
  refine ⟨s,u,w,fun a => ?_,?_⟩
  · filter_upwards [w.regular,h] with x hx k
    exact hx.mpr (k.2.1 a)
  filter_upwards [w.regular,h,block H μ l z t] with x hx k b m v
  have a : r x := k.2.2 (hx.mp m)
  have q : d.plane (u x) = LinearMap.range (diff e i g x) := by
    rw [show u x = a.choose by simp [u,a]]
    exact a.choose_spec
  have j : diff e i g x v ∈ d.plane (u x) := by rw [q];exact LinearMap.mem_range_self _ _
  rw [← b,LinearMap.comp_apply]
  have y : d.graph (u x) ((proj d 0 (diff e i g x v)).val) = d.graph (u x) (diff e i g x v) := by
    let l := diff e i g x v
    change d.graph (u x) ((d.row 0).starProjection l) = d.graph (u x) l
    exact congrArg (fun z => (NormedSpace.exp (d.total (u x)) : V →L[ℝ] V) z)
      (Submodule.starProjection_eq_self_iff.mpr ((d.row 0).starProjection_apply_mem l))
  exact (y.trans (d.on_plane _ j)).symm

end QINilpotent.PaperII.Short
