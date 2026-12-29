module

public import QINilpotent.PaperII.Carnot.Generation

/-! A derivative is realised when its parameter map has a continuous
lift acting on the invariant set. Products of such words add their
derivatives at zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Lifted
open Module Filter Topology Set
open scoped ContDiff

variable {G L V N : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [TopologicalSpace N] {π : N → G} {T : Set N} {A B : L →L[ℝ] L}

structure Steps (e : ExpChart G L) (i : V →ₗ[ℝ] L) (π : N → G) (T : Set N) where
  go : V → ℝ × N → N
  cont : ∀ v, Continuous (go v)
  zero : ∀ v n, go v (0,n) = n
  back : ∀ v t n, go v (-t,go v (t,n)) = n
  stay : ∀ v t n, n ∈ T → go v (t,n) ∈ T
  proj : ∀ v t n, π (go v (t,n)) = π n * e.exp (t • i v)

def Realised (e : ExpChart G L) (π : N → G) (T : Set N) (A : L →L[ℝ] L) : Prop :=
  ∃ (f : L → L) (b : L × N → N), f 0 = 0 ∧ ContDiff ℝ ∞ f ∧ HasFDerivAt f A 0 ∧
    Continuous b ∧ (∀ n ∈ T, b (0,n) = n) ∧
    ∀ z n, n ∈ T → b (z,n) ∈ T ∧ π (b (z,n)) = π n * e.exp (f z)

omit [IsTopologicalGroup G] in
theorem Realised.zero : Realised e π T 0 := by
  refine ⟨fun _ => 0,Prod.snd,rfl,contDiff_const,hasFDerivAt_const _ _,continuous_snd,
    fun _ _ => rfl,fun _ n h => ⟨h,?_⟩⟩
  simp [e.zero]

omit [IsTopologicalGroup G] in
theorem Realised.add (law : ContDiff ℝ ∞ e.product) (a : Realised e π T A)
    (b : Realised e π T B) : Realised e π T (A+B) := by
  obtain ⟨f,u,hf,cf,df,cu,ou,mu⟩ := a
  obtain ⟨g,v,hg,cg,dg,cv,ov,mv⟩ := b
  refine ⟨fun z => e.product (f z,g z),fun p => v (p.1,u p),?_,law.comp (cf.prodMk cg),?_,
    cv.comp (continuous_fst.prodMk cu),?_,?_⟩
  · simp [hf,hg,ExpChart.product,e.zero,e.exp.symm_apply_eq.mpr e.zero.symm]
  · have H : HasFDerivAt e.product (fderiv ℝ e.product 0) (f 0,g 0) := by
      rw [hf,hg]
      exact e.smooth.hasFDerivAt
    apply (H.comp 0 (df.prodMk dg)).congr_fderiv
    ext x
    exact e.product_derivative _ _
  · intro n hn
    simp only [ou n hn,ov n hn]
  · intro z n hn
    obtain ⟨h,d⟩ := mu z n hn
    obtain ⟨h',d'⟩ := mv z _ h
    exact ⟨h',by simp [d',d,ExpChart.product,mul_assoc]⟩

end QINilpotent.PaperII.Lifted
