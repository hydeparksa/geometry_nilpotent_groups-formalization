module

public import QINilpotent.PaperI.MovingRelation.Small

/-! At equal endpoints the ordinary outputs cancel. At cubic relations they are sublinear. Both statements now concern the same normalised lift. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (π : Q.Layer 0 →ₗ[ℝ] V) (restore : ∀ v, β (π v) = v)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Cocycle μ G d}
    (reg : UniformFirst e (ordinary F (Q.project 0))) {A : ℝ≥0}
    (upper : ∀ ω x y, Controls P Q A (x⁻¹*y)
      ((originalMap F ω x)⁻¹ * originalMap F ω y))
variable (Φ : Identification P Q)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (β v).val)
variable (q : W →ₗ[ℝ] M)
    (read : ∀ x ∈ stratum a i 2, q x = a.logHom Q.chart γ hg.cont x)

include hc hg restore reg upper mark read

theorem normal_checks :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω b r, 1 ≤ r → ∀ k,
      Checks S (relators a i q) (fun w => Q.dil r⁻¹ (measured Q S π γ F ρ ω b w))
        k r (B*r^(-(1/4):ℝ)) := by
  obtain ⟨C,hC,err⟩ := scaled_error P Q S hc hg π restore reg upper
  obtain ⟨J,hJ,h⟩ := cubic_small P Q S hc hg upper Φ mark q read
  refine ⟨(C+C)+J,by positivity,fun ω b r hr k => ?_⟩
  let x (w : List V) := Q.dil r⁻¹ (actualLog S d (increments F ρ ω b) w)
  let y (w : List V) := Q.dil r⁻¹ (measured Q S π γ F ρ ω b w)
  have he (w) (hw : Fits k r w) : dist (x w) (y w) ≤ C*r^(-(1/4):ℝ) := by
    rw [dist_eq_norm]
    refine (err ω b r hr w hw.2).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one r]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) hC
  have pos := zero_lt_one.trans_le hr
  constructor
  · intro w v hw hv same
    have eq : x w = x v := by simp only [x,actualLog,same]
    rw [← dist_eq_norm,add_mul,add_mul]
    refine (dist_triangle (y w) (x w) (y v)).trans
      ((add_le_add ?_ ?_).trans (le_add_of_nonneg_right (by positivity)))
    · rw [dist_comm]; exact he _ hw
    · rw [eq]; exact he _ hv
  · intro w hw rel
    rw [← dist_zero_right,add_mul,add_mul]
    refine (dist_triangle (y w) (x w) 0).trans (add_le_add ?_ ?_)
    · rw [dist_comm]
      exact (he _ hw).trans (le_add_of_nonneg_right (by positivity))
    · rw [dist_zero_right]; exact h ω b r hr w hw.2 rel

end QINilpotent.PaperI.Moving
