module

public import QINilpotent.PaperII.ShortAtoms.Recovery
public import QINilpotent.PaperII.ShortLeaves.Push
public import QINilpotent.PaperII.Projection.Polarisation

/-! A finite basis in each annihilator suffices, since products of arbitrary compatible forms in the same row are allowed. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {σ : ℂ →L[ℝ] d.row 0}

theorem plane_splits {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {T : ℂ →L[ℝ] U} (a : Projection.Pair T) : Splits T := by
  refine ⟨Projection.test (T 1) (T I),fun z => ?_⟩
  have v : T z = z.re • T 1 + z.im • T I := by
    conv_lhs => rw [← z.re_add_im]
    rw [← mul_one (z.re:ℂ),← Complex.real_smul,← Complex.real_smul,map_add,map_smul,map_smul]
  rw [Complex.ext_iff,Projection.test_re,Projection.test_im,v]
  have h : ⟪T I,T 1⟫ = 0 := by rw [real_inner_comm,a.orthogonal]
  simp only [inner_add_right,real_inner_smul_right,a.orthogonal,
    h,real_inner_self_eq_norm_sq,a.first,a.second,mul_zero,
    one_pow,mul_one,add_zero,zero_add,and_self]

noncomputable def slot (d : Loss.System J T W) (s : d.indices) :=
  Finset.univ.filter (fun t : d.indices => d.height t.val < d.height s.val)

theorem slot_mono (d : Loss.System J T W) {s t : d.indices} (b : d.height s.val < d.height t.val) :
    (slot d s).card < (slot d t).card := by
  apply Finset.card_lt_card
  constructor
  · intro j h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.trans b⟩
  intro a
  exact lt_irrefl _ (Finset.mem_filter.mp (a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))).2

noncomputable abbrev Tests (d : Loss.System J T W) (σ : ℂ →L[ℝ] d.row 0) (s : d.indices) :=
  Projection.annihilator (parameter d s) σ

abbrev Probe (d : Loss.System J T W) (σ : ℂ →L[ℝ] d.row 0) :=
  Σ s : d.indices, Fin (finrank ℝ (Tests d σ s))

noncomputable def testBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ (E →L[ℝ] ℂ)) :
    Module.Basis (Fin (finrank ℝ S)) ℝ S := by
  letI : Module.Free ℝ S := Module.Free.of_divisionRing ℝ S
  exact finBasis ℝ S

noncomputable def form (r : Probe d σ) : d.row r.1.val →L[ℝ] ℂ :=
  (testBasis (Tests d σ r.1) r.2).val

noncomputable def probe (r : Probe d σ) : V →L[ℝ] ℂ :=
  (form r).comp (proj d r.1.val).toContinuousLinearMap

noncomputable def order (r : Probe d σ) := (slot d r.1).card

theorem form_compatible (r : Probe d σ) (z : d.part r.1.val) :
    form r (parameter d r.1 z (σ I)) = I • form r (parameter d r.1 z (σ 1)) :=
  (testBasis (Tests d σ r.1) r.2).property z

theorem form_separates (a : Projection.Pair σ) {s : d.indices}
    (b : Projection.Scaled (parameter d s)) {x y : d.row s.val}
    (t : ∀ k, form (d := d) (σ := σ) ⟨s,k⟩ x = form (d := d) (σ := σ) ⟨s,k⟩ y) :
    x = y := by
  by_contra v
  obtain ⟨ℓ,q⟩ := b.separates a (sub_ne_zero.mpr v)
  apply q
  let f : Tests d σ s →ₗ[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℝ ℂ (x-y)).toLinearMap.comp (Tests d σ s).subtype
  have e : f = 0 := by
    apply (testBasis (Tests d σ s)).ext
    intro k
    change form (d := d) (σ := σ) ⟨s,k⟩ (x-y) = 0
    rw [map_sub,t,sub_self]
  exact LinearMap.congr_fun e ℓ

end QINilpotent.PaperII.Short
