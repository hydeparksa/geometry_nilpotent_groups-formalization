module

public import QINilpotent.PaperII.Graph.Detect

/-! For a locally bounded field, the vanishing weak
derivative is equivalent to invariance under each fixed shift.
The directions of invariance form a vector space. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem derivative_of_shifts [IsMulRightInvariant μ] (law : smoothLaw e)
    {f : G → ℝ} (hf : LocalField μ f) {v : L}
    (h : ∀ t : ℝ, ∀ᵐ x ∂μ, f (x * e.exp (t • v)) = f x) :
    annihilates μ e v f := by
  intro φ
  have eq (t : ℝ) : (∫ x, (Weak.shift law v t φ).val x * f x ∂μ) =
      ∫ x, φ.val x * f x ∂μ := by
    refine Eq.trans (integral_mul_right_eq_self (μ := μ)
      (fun x => (Weak.shift law v t φ).val x * f x) (e.exp (t • v))).symm ?_
    apply integral_congr_ae
    filter_upwards [h t] with x hx
    rw [shift_val,undo,hx]
  have d := moving_local law v φ hf.integrable 0
  simp only [eq,shift_zero,testField_val] at d
  exact neg_eq_zero.mp (d.unique (hasDerivAt_const _ _))

def directions (law : smoothLaw e) (i : V →ₗ[ℝ] L) {f : G → ℝ} (h : LocalField μ f) :
    Submodule ℝ V where
  carrier := {v | annihilates μ e (i v) f}
  zero_mem' := by
    intro φ
    simp [field]
  add_mem' := by
    intro v w hv hw φ
    have d := field_int law h φ
    simp only [field,map_add,add_mul]
    erw [integral_add (d (i v)) (d (i w)),hv φ,hw φ,add_zero]
  smul_mem' := by
    intro c v hv φ
    simp only [field,map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
    erw [hv φ,mul_zero]

variable {ι : Type*} {R : ι → Submodule ℝ V} {d a b : ι} {z : V}

theorem one_direction (r : Decomposition H.horizontal R)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (hv : v ∈ R a) (hw : w ∈ R a) (ind : LinearIndependent ℝ ![v,w])
    (hu : u ∈ R b) (ne : a ≠ b) (f : e.ad (i v) (i u) = 0) (g : e.ad (i w) (i u) = 0)
    (hz : z ∈ R a) (nz : z ≠ 0) (d : ι) :
    annihilates μ e (i u) (indicator H B z (R d)) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  obtain ⟨J,c,k⟩ := r.projection d
  have q : Projection R d J := ⟨c,k⟩
  have m := recover (μ := μ) r hf hi q hv hw ind hz nz
  apply derivative_of_shifts H.smooth (indicator_local H hf z (R d))
  intro t
  let y := e.exp (t • i u)
  have shifts : ∀ᵐ x ∂μ, ∀ n, sample H B J v w n (x*y) = sample H B J v w n x := by
    refine ae_all_iff.mpr fun n => ?_
    let p := probes V n
    have h := cone_weight p.1 p.2
    exact (defect_derivative r hf hi q hv hw hu ne f g h p.2).shift_eq H.smooth
      (defect_local H hf J h p.2 v w) t
  filter_upwards [m,(quasiMeasurePreserving_mul_right μ y).ae m,shifts] with x hx hy ht
  have eq : indicator H B z (R d) (x*y) ≠ 0 ↔ indicator H B z (R d) x ≠ 0 := by
    rw [hy,hx]
    simp only [ht]
  by_cases a : indicator H B z (R d) x ≠ 0
  · exact (flag_one (eq.mpr a)).trans (flag_one a).symm
  exact (not_ne_iff.mp (mt eq.mp a)).trans (not_ne_iff.mp a).symm

end QINilpotent.PaperII.Graph
