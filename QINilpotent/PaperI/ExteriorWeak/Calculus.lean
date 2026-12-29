module

public import QINilpotent.PaperI.ExteriorWeak.Product

/-! The weak product identity in the original Hilbert space, and the
factor of two for the derivative of the square of an increment. -/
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

noncomputable def raise (all : ∀ X, All (α X)) : L →ₗ[ℝ] Fourth μ where
  toFun X := fourth (α X)
  map_add' X Y := by
    apply embed_injective
    rw [map_add embed,embed_fourth (all _),embed_fourth (all _),embed_fourth (all _),map_add]
  map_smul' t X := by
    apply embed_injective
    rw [map_smul embed,embed_fourth (all _),embed_fourth (all _),map_smul,RingHom.id_apply]

omit [FiniteDimensional ℝ L] in
theorem lower_raise : Window.lower (raise all) = α :=
  LinearMap.ext fun X => embed_fourth (all X)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem raised_increment (g : G) : Window.increment R e (raise all) g =
    fourth (Scalar.integral e S α g) := by
  rw [← fourth_embed (Window.increment _ _ _ _),Window.embed_increment,lower_raise]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem raised_orbit (hx : All x) (g : G) :
    R.T g (fourth x) = fourth (S.T g x) := by
  rw [← fourth_embed (R.T g _),← R.lift,embed_fourth hx]

noncomputable def multiplied (f : G → Hilbert μ) (S : Action G (Hilbert μ))
    (x : Hilbert μ) (g : G) := Areas.product (f g) (S.T g x)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem factor_eq (hx : All x) : factor e R (raise all) (fourth x) =
    multiplied (Scalar.integral e S α) S x := by
  funext g
  rw [factor,raised_increment,raised_orbit _ hx]
  rfl

include C strong closed all

theorem product_curl (hx : All x) (hy : All y) (hz : All z)
    (curl : StationaryCurl S e X Y x y z) :
    let f := Scalar.integral e S α
    Curl e R X Y (multiplied f S y) (multiplied f S x)
      (multiplied f S z + orbit S (Areas.product (α X) y - Areas.product (α Y) x)) := by
  have hc : Scalar.Closed S e (Window.lower (raise all)) := by rwa [lower_raise]
  have h₀ : StationaryCurl S e X Y (embed (fourth x)) (embed (fourth y)) (embed (fourth z)) := by
    rwa [embed_fourth hx,embed_fourth hy,embed_fourth hz]
  have hh := factor_curl R (raise all) C strong hc h₀
  rw [factor_eq R all hy,factor_eq R all hx,factor_eq R all hz] at hh
  exact hh

include R in
omit C strong closed [IsTopologicalGroup G] in
theorem sq_cont : Continuous (fun y => Areas.product
    (Scalar.integral e S α y) (Scalar.integral e S α y)) := by
  have hc : Continuous (fun y => fourth (Scalar.integral e S α y)) := by
    simp_rw [← raised_increment R all]
    exact Window.increment_cont
  exact (Mark.times.continuous.comp hc).clm_apply hc

include R in
theorem sq_deriv (g : G) (X : L) :
    let f := Scalar.integral e S α
    HasDerivAt (fun t : ℝ => Areas.product (f (g * e.exp (t • X))) (f (g * e.exp (t • X))))
      ((2:ℝ) • multiplied f S (α X) g) 0 := by
  intro f
  have hc : Scalar.Closed S e (Window.lower (raise all)) := by rwa [lower_raise]
  have df : HasDerivAt (fun t : ℝ => fourth (f (g * e.exp (t • X))))
      (fourth (S.T g (α X))) 0 := by
    simp_rw [show ∀ y, fourth (f y) = Window.increment R e (raise all) y from
      fun y => (raised_increment R all y).symm,Window.product C strong hc]
    rw [← raised_orbit R (all X)]
    exact ((R.T g).hasFDerivAt.comp_hasDerivAt 0 (four_derivative R (raise all) X)).const_add _
  have hh := (Mark.times.hasFDerivAt.comp_hasDerivAt 0 df).clm_apply df
  simp only [Function.comp_apply,zero_smul,e.zero,mul_one] at hh
  rw [times_comm (fourth (S.T g _)),← two_smul ℝ] at hh
  exact hh

end Exterior

end QINilpotent.PaperI
