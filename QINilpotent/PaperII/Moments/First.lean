module

public import QINilpotent.PaperII.Moments.System

/-! Polynomial first moments by the finite type theorem of §2.
Only the symbol calculation for the projected gradient is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open Projected

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Basis ι ℝ V) (w : Basis κ ℝ E)

include v in
theorem Equation.first (h : Equation H μ F s X R g u) (n : NoRankOne X)
    (z : Density d (fun _ => 1) (fun _ => a₀)) (j : κ) :
    ∃ p, IsPoly e p ∧ Density d (fun x => w.coord j (g x)) p := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  let A := projection (matrices v w X)
  have f : rankFree A := (rankFree_projection _).mpr (n.arrays v w)
  obtain ⟨_,_,a⟩ := finite_type H v (Projected.graded A) ((symbols A).mpr f)
  choose q k l using h.row_density v w z
  choose b t using fun i => order (k i)
  let N := ∑ i, b i
  have r : ∀ B ∈ range (row A), ∃ p, Poly (N+1) p ∧ Represents (μ.map e.exp.symm)
      (FiniteType.evaluate (columns v H W) (components w d h.lip) B) p := by
    rintro _ ⟨i,rfl⟩
    exact ⟨q i,(t i).mono (Nat.succ_le_succ (Finset.single_le_sum (f := b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))),l i⟩
  obtain ⟨p,hp,m⟩ := a (μ.map e.exp.symm) W d.window.target d.window.connected
    (components w d h.lip) N r j
  exact ⟨_,(IsPoly.chart e (of_order hp)).map Complex.reLm,real_density m⟩

theorem Equation.value (h : Equation H μ F s X R g u) (n : NoRankOne X)
    (b : Window F U W) (t : Positive μ F s U W) :
    ∃ P : G → E, IsPoly e P ∧ ∀ᵐ x ∂μ, x ∈ s → Fits F U W x → g x = P (F x) := by
  let d : Data H μ F s U W := ⟨h.law,b⟩
  obtain ⟨a,z⟩ := zeroth d
  let w := finBasis ℝ E
  choose p k l using h.first (finBasis ℝ V) w n z
  let P (x : G) := w.equivFun.symm fun j => p j x / a
  have y (x j) : w.coord j (P x) = p j x / a := congrFun (w.equivFun.apply_symm_apply _) j
  refine ⟨P,IsPoly.of_basis w fun j => ?_,?_⟩
  · simp_rw [y,div_eq_mul_inv]
    exact (k j).smul (.const _ _)
  filter_upwards [ae_all_iff.mpr fun j =>
    z.recover h.nonsingular t (lip_coord w h.lip j).continuous (l j) (k j)] with x q m f
  apply w.ext_elem
  intro j
  rw [← Basis.coord_apply,← Basis.coord_apply,y,q j m f]

end QINilpotent.PaperII.Moments
