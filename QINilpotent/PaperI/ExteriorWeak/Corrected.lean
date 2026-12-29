module

public import QINilpotent.PaperI.ExteriorWeak.Calculus

/-! The quadratic shear corrects the component in the exterior
direction. Its curl cancels the last twisted linear term. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable (R : FourthAction S) {α : L →ₗ[ℝ] Hilbert μ} {c : ℕ} (C : CentralFiltration e c)
    (strong : S.Strong) (closed : Scalar.Closed S e α) (all : ∀ X, All (α X))
    {x y z : Hilbert μ}
variable {β : L →ₗ[ℝ] Hilbert μ} (hb : ∀ X, All (β X))
    (t : ℝ) (curl : StationaryCurl S e X Y (β X) (β Y) (β (e.ad X Y) - t • α Y))

noncomputable def corrected (f : G → Hilbert μ) (S : Action G (Hilbert μ))
    (x : Hilbert μ) (t : ℝ) :=
  multiplied f S x + (-(t / 2)) • (fun g => Areas.product (f g) (f g))

include R in
omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem multiplied_sub (f : G → Hilbert μ) (hx : All x) (hy : All y) :
    multiplied f S (x - t • y) = multiplied f S x - t • multiplied f S y := by
  have he : fourth (x - t • y) = fourth x - t • fourth y := by
    apply embed_injective
    rw [embed_fourth (hx.sub (hy.smul _)),map_sub,map_smul,embed_fourth hx,embed_fourth hy]
  funext g
  simp only [multiplied,Areas.product,← raised_orbit R hx,← raised_orbit R hy,
    ← raised_orbit R (hx.sub (hy.smul t)),he,Pi.sub_apply,Pi.smul_apply]
  rw [map_sub,map_smul,map_sub,map_smul]

include C strong closed all

omit all [IsProbabilityMeasure μ] in
theorem scalar_velocity (X : L) :
    ∀ g, HasDerivAt (fun t : ℝ => Scalar.integral e S α (g * e.exp (t • X))) (S.T g (α X)) 0 := by
  intro g
  simp_rw [Scalar.cocycle C strong closed]
  exact ((S.T g).hasFDerivAt.comp_hasDerivAt 0 (Scalar.derivative strong X)).const_add _

omit all in
theorem increment_curl : Curl e R X Y (Scalar.integral e S α) 0 (orbit S (α X)) := by
  have h := Curl.direct (R := R) (Y := Y) (W := 0) (W' := 0)
    (integral_continuous (e := e) (α := α) strong) continuous_const (strong (α X)) continuous_const
    (scalar_velocity C strong closed X) (fun _ => hasDerivAt_const _ _)
  rw [sub_zero] at h
  exact h

theorem square_curl :
    let f := Scalar.integral e S α
    Curl e R X Y 0 (fun g => Areas.product (f g) (f g))
      (-((2:ℝ) • multiplied f S (α Y))) := by
  intro f
  have hv : Continuous (multiplied f S (α Y)) := by
    rw [← factor_eq R all (all Y)]
    exact factor_cont _ _ _
  have h := Curl.direct (R := R) (X := X) (Y := Y) (V := 0) (V' := 0)
    continuous_const (sq_cont (e := e) (R := R) all) continuous_const
    (hv.const_smul (2:ℝ)) (fun _ => hasDerivAt_const _ _) (fun g => sq_deriv (R := R) C strong closed all g Y)
  rw [zero_sub] at h
  exact h

include hb curl in
theorem corrected_curl :
    let f := Scalar.integral e S α
    Curl e R X Y (multiplied f S (β Y)) (corrected f S (β X) t)
      (multiplied f S (β (e.ad X Y)) +
       orbit S (Areas.product (α X) (β Y) - Areas.product (α Y) (β X))) := by
  intro f
  have h := product_curl R C strong closed all (hb _) (hb _) ((hb _).sub ((all _).smul _)) curl
  have q := h.add ((square_curl (X := X) (Y := Y) R C strong closed all).scale (-(t/2)))
  rw [smul_zero,add_zero,smul_neg,neg_smul _ ((2:ℝ) • multiplied _ _ _),neg_neg,smul_smul,
    show t/2*2=t by ring,multiplied_sub (R := R) t _ (hb _) (all _),
    add_right_comm,sub_add_cancel] at q
  exact q

end Exterior

end QINilpotent.PaperI
