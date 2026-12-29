module

public import QINilpotent.PaperII.ShortAtoms.Jets

/-! Elementary calculus for horizontal products and for their relative Cauchy–Riemann derivatives. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Admissible Stratified Graph Area Complex
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {ι : Type*} {a : ι → G → ℂ} {p : ι → Prop} {b f g : G → ℂ}
    {y x : G} {h : AreaMap H μ F univ}

omit [Group G] [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem lip_mul (q : LocallyLipschitz f) (w : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) :=
  (show ContDiff ℝ 1 (fun z : ℂ × ℂ => z.1 * z.2) by fun_prop).locallyLipschitz.comp
    (q.prodMk w)

omit [Group G] [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem lip_mon (q : ∀ j, LocallyLipschitz (a j)) (l : List ι) :
    LocallyLipschitz (mon a l) := by
  induction l with
  | nil => exact (LipschitzWith.const 1).locallyLipschitz
  | cons j _ ih => exact lip_mul (q j) ih

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem cost_mon (q : ∀ j, Cost 0 (a j)) (l : List ι) : Cost 0 (mon a l) := by
  induction l with
  | nil => exact Cost.bounded (fun _ => (norm_one (α := ℂ)).le)
  | cons j _ ih => exact (q j).mul ih

omit [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem twist_const (H : Stratified e D i c) (F : G → G) (T : ℂ →L[ℝ] V)
    (w : ℂ) (x : G) : twist H F T (fun _ => w) x = 0 := by
  have t : diff e i (fun _ => w) x = 0 := diff_at (fun _ => hasDerivAt_const _ _)
  simp only [twist,relativeD,t,LinearMap.zero_apply,smul_zero,sub_zero]

theorem twist_mul (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (F : G → G) (T : ℂ →L[ℝ] V) (q : LocallyLipschitz f) (w : LocallyLipschitz g) :
    ∀ᵐ x ∂μ, twist H F T (fun z => f z * g z) x =
      twist H F T f x * g x + f x * twist H F T g x := by
  filter_upwards [basis_ae H μ q,basis_ae H μ w] with x u v
  have d : diff e i (fun z => f z * g z) x = g x • diff e i f x + f x • diff e i g x := by
    apply (finBasis ℝ V).ext
    intro j
    rw [diff_basis,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm (g x)]
    simpa only [Stratified.along,zero_smul,e.zero,mul_one] using! ((u j).fun_mul (v j)).deriv
  simp only [twist,relativeD,d,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem AreaMap.mass_split (h : AreaMap H μ F univ)
    (t : ∀ᵐ x ∂μ, b x = f x + g x) :
    mass e D F b =ᵐ[μ] mass e D F f + mass e D F g := by
  filter_upwards [h.mass_congr (g := fun x => f x + g x) t,h.finite] with x q r
  exact q.trans (mass_add r)

end QINilpotent.PaperII.Short
