module

public import QINilpotent.Common.Directions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Products of one-parameter subgroups give an open neighbourhood
when their directions span. The subgroup then contains every element
by the existence of arbitrarily small roots. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Module Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Subgroup G}

/-- A derivative at zero realised by a smooth map into the subgroup
in exponential coordinates. -/
def realised (e : ExpChart G L) (S : Subgroup G) (A : L →L[ℝ] L) : Prop :=
  ∃ f : L → L, f 0 = 0 ∧ ContDiff ℝ ∞ f ∧ HasFDerivAt f A 0 ∧ ∀ x, e.exp (f x) ∈ S

theorem realised.linear {A : L →L[ℝ] L} (h : ∀ x, e.exp (A x) ∈ S) : e.realised S A :=
  ⟨A,map_zero _,A.contDiff,A.hasFDerivAt,h⟩

theorem realised.zero : e.realised S 0 := realised.linear (by simp [e.zero])

variable (law : ContDiff ℝ ∞ e.product)

include law in
theorem realised.add {A B : L →L[ℝ] L} (ha : e.realised S A) (hb : e.realised S B) :
    e.realised S (A+B) := by
  obtain ⟨f,hf,cf,df,mf⟩ := ha
  obtain ⟨g,hg,cg,dg,mg⟩ := hb
  refine ⟨fun x => e.product (f x,g x),?_,law.comp (cf.prodMk cg),?_,?_⟩
  · simp [hf,hg,product,e.zero,e.exp.symm_apply_eq.mpr e.zero.symm]
  · have H : HasFDerivAt e.product (fderiv ℝ e.product 0) (f 0,g 0) := by
      rw [hf,hg]
      exact e.smooth.hasFDerivAt
    apply (H.comp 0 (df.prodMk dg)).congr_fderiv
    ext x
    exact e.product_derivative _ _
  · intro x
    simpa [product] using S.mul_mem (mf x) (mg x)

include law in
theorem realised.sum {ι : Type*} (s : Finset ι) (A : ι → L →L[ℝ] L)
    (h : ∀ j, e.realised S (A j)) : e.realised S (∑ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact realised.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact realised.add law (h a) ih

include law in
theorem realised.direction {v : L} (h : v ∈ e.directions S) (l : L →L[ℝ] ℝ) :
    e.realised S (l.smulRight v) := by
  unfold directions at h
  induction h using Submodule.span_induction generalizing l with
  | mem x hx => exact realised.linear (fun y => hx (l y))
  | zero =>
    rw [show l.smulRight (0 : L) = 0 by ext; simp]
    exact realised.zero
  | add x y _ _ a b =>
    rw [show l.smulRight (x+y) = l.smulRight x + l.smulRight y by ext; simp [smul_add]]
    exact realised.add law (a l) (b l)
  | smul r x _ a =>
    rw [show l.smulRight (r • x) = (r • l).smulRight x by
      ext z
      simp [smul_comm (l z) r,smul_smul]]
    exact a _

theorem top_of_neighbourhood (e : ExpChart G L) (h : e.exp ⁻¹' (S : Set G) ∈ 𝓝 0) :
    S = ⊤ := by
  apply top_unique
  intro g _
  let x := e.exp.symm g
  have lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x) atTop (𝓝 0) := by
    simpa only [zero_smul,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const x
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and (lim.eventually h)).exists
  have mem : e.exp ((n : ℝ)⁻¹ • x) ∈ S := hs
  have pow := S.pow_mem mem n
  rwa [e.nat_pow,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne'),show e.exp x = g from
    e.exp.apply_symm_apply _] at pow

variable [FiniteDimensional ℝ L]

include law in
theorem top_of_directions (h : e.directions S = ⊤) : S = ⊤ := by
  let b := finBasis ℝ L
  let A := fun j => (b.coord j).toContinuousLinearMap.smulRight (b j)
  have eq : ∑ j, A j = ContinuousLinearMap.id ℝ L := by
    ext x
    rw [sum_apply]
    exact b.sum_repr x
  have r := realised.sum law Finset.univ A (S := S) (fun j =>
    realised.direction law (v := b j) (by rw [h]; exact Submodule.mem_top) _)
  rw [eq] at r
  obtain ⟨f,hf,cf,df,mf⟩ := r
  have d : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ L : L →L[ℝ] L) 0 :=
    cf.contDiffAt.hasStrictFDerivAt df (by simp)
  have range : Set.range f ∈ 𝓝 0 := by
    simpa only [d.map_nhds_eq_of_equiv,hf] using (range_mem_map (m := f) (f := 𝓝 0))
  apply top_of_neighbourhood e
  apply mem_of_superset range
  rintro _ ⟨x,rfl⟩
  exact mf _

end QINilpotent.ExpChart
