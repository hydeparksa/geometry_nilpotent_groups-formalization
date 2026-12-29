module

public import QINilpotent.PaperII.Scale.Integration

/-! The linearised left differential of a distribution and its
commutator identity. If the differential maps horizontal vectors to
horizontal ones, the components above each input weight vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} {k : Test e Ω →ₗ[ℝ] L}

noncomputable def differential (k : Test e Ω →ₗ[ℝ] L) (ζ : Test e Ω) : L →L[ℝ] L :=
  -(k.comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap - e.ad (k ζ)

def Contact (k : Test e Ω →ₗ[ℝ] L) : Prop :=
  ∀ (ζ : Test e Ω) v, differential H k ζ (i v) ∈ stratum e i 0

theorem differential_apply (k : Test e Ω →ₗ[ℝ] L) (ζ : Test e Ω) (x : L) :
    differential H k ζ x = -k (testField H.smooth Ω x ζ) + e.ad x (k ζ) := by
  rw [ExpChart.ad_skew H.smooth x,← sub_eq_add_neg]
  rfl

theorem differential_bracket (k : Test e Ω →ₗ[ℝ] L) (ζ : Test e Ω) (x y : L) :
    differential H k ζ (e.ad x y) =
      -differential H k (testField H.smooth Ω x ζ) y +
        differential H k (testField H.smooth Ω y ζ) x +
        e.ad x (differential H k ζ y) - e.ad y (differential H k ζ x) := by
  have br : bracket H.triangular x y = e.ad x y := (ExpChart.ad_deriv_apply H.smooth x y).deriv
  have d := testField_bracket H.smooth H.triangular x y ζ
  rw [br] at d
  simp only [differential_apply,← d,map_sub,map_add,map_neg,ExpChart.ad_leibniz H.smooth x y]
  abel

omit [FiniteDimensional ℝ L] in
theorem component_bracket {p q : ℕ} {x : L} (hx : x ∈ stratum e i p) (y : L) :
    H.layer (p+q+1) (e.ad x y) = e.ad x (H.layer q y) := by
  conv_lhs => rw [← H.sum_layers y]
  rw [map_sum,map_sum]
  by_cases h : q < c
  · rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr h)]
    · exact H.layer_eq (H.ad_mem hx (H.layer_mem q y))
    · intro j _ hj
      exact H.layer_zero (by omega : p+j+1 ≠ p+q+1) (H.ad_mem hx (H.layer_mem j y))
  · have zero := H.layer_mem q y
    rw [H.higher_zero (le_of_not_gt h),Submodule.mem_bot] at zero
    rw [zero,map_zero]
    exact Finset.sum_eq_zero fun j hj => H.layer_zero (by
      have := Finset.mem_range.mp hj
      omega : p+j+1 ≠ p+q+1) (H.ad_mem hx (H.layer_mem j y))

omit [FiniteDimensional ℝ L] in
theorem component_higher {j l : ℕ} (hl : j+1 < l) {y u : L}
    (hy : y ∈ stratum e i j) (hu : u ∈ stratum e i 0) : H.layer l (e.ad y u) = 0 :=
  H.layer_zero (j := j+0+1) (k := l) (x := e.ad y u) (by omega)
    (H.ad_mem (p := j) (q := 0) (x := y) (y := u) hy hu)

theorem Contact.upper (h : Contact H k) {j : ℕ} {x : L} (hx : x ∈ stratum e i j)
    (ζ : Test e Ω) {l : ℕ} (hl : j < l) : H.layer l (differential H k ζ x) = 0 := by
  induction j generalizing x ζ l with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    exact H.layer_zero hl.ne (h ζ v)
  | succ j ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,y,hy,rfl⟩ := hx
      rw [differential_bracket,map_sub,map_add,map_add,map_neg,ih hy _ (by omega : j < l),
        H.layer_zero (by omega : 0 ≠ l) (h (testField H.smooth Ω y ζ) v)]
      have a : H.layer l (e.ad (i v) (differential H k ζ y)) = 0 := by
        have eq : l = 0+(l-1)+1 := by omega
        conv_lhs => rw [eq,component_bracket H (q := l-1) (mem_first_stratum e i v),ih hy ζ (by omega : j < l-1),map_zero]
      have b : H.layer l (e.ad y (differential H k ζ (i v))) = 0 :=
        component_higher H hl hy (h ζ v)
      rw [a,b]
      simp
    | zero => simp
    | add x y _ _ a b => rw [map_add,map_add,a,b,add_zero]
    | smul a x _ b => rw [map_smul,map_smul,b,smul_zero]

end QINilpotent.PaperII.Variation
