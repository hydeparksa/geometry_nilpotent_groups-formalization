module

public import QINilpotent.PaperII.Phase.Lift

/-! Apply the plane theorem upstairs, then project the
closed forms back to the original horizontal coordinates.
The second part of the leaf lemma forces one sign. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} {u : ℂ → V} {s : Set ℂ} {x y : ℂ} {ι : Type*}
variable [FiniteDimensional ℝ V]

theorem Signed.weak {α : Type*} {g : ℂ → α} (d : Signed J u s)
    (j : ∀ v, J (J v) = -v) (l : LocallyLipschitz u) (m : MeasurableSet s)
    (b : Detected s g) (i : Function.Injective g) (θ : Form V 1) :
    Leaf.weakClosed volume (fun x => flag s x • θ.compContinuousLinearMap (fderiv ℝ u x)) := by
  obtain ⟨S,h,r,t⟩ := b
  let : Fintype S := h.fintype
  let a : S → ℂ → ℂ := fun n => n.val
  have p (n) : Positive s (a n) := r _ n.property
  have e : Function.Injective (Phase.lift u a) := by
    intro x y w
    exact i (t x y fun n z => congrArg (fun v => v.2 ⟨n,z⟩) w)
  let L := ContinuousLinearMap.fst ℝ V (S → ℂ)
  have w := d.lift p
  obtain ⟨ξ,k⟩ := Plane.linear_form θ
  apply (all_coordinates w.oriented (square j) (local_lift l p) e m (ξ.comp L)).weak m
  filter_upwards [w] with x f v
  have z : fderiv ℝ u x = L.comp (fderiv ℝ (Phase.lift u a) x) :=
    (L.hasFDerivAt.comp x f.1.hasFDerivAt).fderiv
  rw [z,smul_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,k]
  rfl

theorem bounded (m : MeasurableSet s) : Leaf.Bounded (flag s) := by
  refine ⟨measurable_const.indicator m,1,fun x => ?_⟩
  by_cases e : x ∈ s <;> simp [flag,e]

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    {f : ℂ → G} {k l : ℝ≥0}

theorem constant (H : Stratified e D i c) (a : LipschitzWith k f) (b : AntilipschitzWith l f)
    (j : ∀ v, J (J v) = -v) (d : Signed J (H.horizontal.p ∘ f) s) (m : MeasurableSet s) :
    (∀ᵐ x, x ∈ s) ∨ (∀ᵐ x, x ∉ s) := by
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  have h := d.weak j (u.comp a).locallyLipschitz m (detect H a j d) b.injective
  obtain ⟨r,w⟩ := Leaf.mult_leaf_two H a b (by simp : 1 < finrank ℝ ℂ) (bounded m) h
  by_cases e : r = 1
  · left
    filter_upwards [w] with x t
    by_contra v
    simp [flag,v,e] at t
  right
  filter_upwards [w] with x t v
  exact e (by simpa [flag,v] using t.symm)

end QINilpotent.PaperII.Phase
