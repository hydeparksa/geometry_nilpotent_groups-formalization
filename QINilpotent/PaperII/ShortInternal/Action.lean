module

public import QINilpotent.PaperII.ShortSweep.Theorem
public import QINilpotent.PaperII.FirstRow.Internal
public import QINilpotent.PaperII.ShortTop.Absolute

/-! Actions of internal roots on the loss spaces and their orthogonal complements. Zero loss includes the torus. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X W : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {Y : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {P Q : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {R : Type*} [AddCommGroup R] [Module ℝ R] {k₀ r₀ : R}
    {d : Loss.System M T R}

def Actor (d : Loss.System M T R) (X : V →L[ℝ] V) :=
  ∃ α, d.label α = 0 ∧ X ∈ rootSpace M T α

namespace Actor

theorem internal (h : Actor d X) : FirstRow.Internal d X := by
  obtain ⟨_,m,a⟩ := h
  exact FirstRow.internal a m

theorem alg (h : Actor d X) : X ∈ MatrixGroup.alg M := by
  obtain ⟨_,_,a⟩ := h
  exact a.1

theorem transpose (h : Actor d X) : Actor d (X†) := by
  obtain ⟨α,m,a⟩ := h
  exact ⟨-α,by rw [map_neg,m,neg_zero],d.torus.adj_root d.closed d.polar a⟩

theorem row (h : Actor d X) (k : R) : X ∈ preserving (d.row k) := by
  obtain ⟨α,m,a⟩ := h
  intro v t
  simpa only [add_zero] using d.shift (d.in_band a (j := 0) (by rw [map_neg,m,neg_zero])) t

theorem ortho (_h : Actor d X) {E : Submodule ℝ V} (t : X† ∈ preserving E) :
    X ∈ preserving Eᗮ := by
  intro x a y b
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact a _ (t _ b)

theorem perp (h : Actor d X) (k : R) : X ∈ preserving (d.row k)ᗮ := h.ortho (h.transpose.row k)

theorem torus (d : Loss.System M T R) (z : T) : Actor d z.val :=
  ⟨0,map_zero _,d.torus.le z.property,fun a => by
    rw [d.torus.comm a.property z.property,LinearMap.zero_apply,zero_smul]⟩

noncomputable def onFace (h : Actor d X) : d.row 0 →L[ℝ] d.row 0 :=
  (X.toLinearMap.restrict (h.row 0)).toContinuousLinearMap

theorem onFace_apply (h : Actor d X) (v : d.row 0) : (h.onFace v).val = X v.val := rfl

theorem onFace_flow (h : Actor d X) (t : ℝ) (v : d.row 0) :
    (flow h.onFace t v).val = flow X t v.val := by
  let f (s : ℝ) := flow X (-s) (flow h.onFace s v).val
  have der (s : ℝ) : HasDerivAt f 0 s := by
    have q := (flow_reverse X s).clm_apply
      ((d.row 0).subtypeL.hasFDerivAt.comp_hasDerivAt s (flow_vector h.onFace s v))
    change HasDerivAt f (-(flow X (-s) (X (flow h.onFace s v).val)) +
      flow X (-s) (X (flow h.onFace s v).val)) s at q
    rwa [neg_add_cancel] at q
  have k := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) t 0
  simpa only [f,flow_inverse,neg_zero,flow_zero,ContinuousLinearMap.id_apply] using
    congrArg (flow X t) k

end Actor

end QINilpotent.PaperII.Short
