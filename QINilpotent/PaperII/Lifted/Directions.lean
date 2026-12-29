module

public import QINilpotent.PaperII.Lifted.Realisation

/-! Lifts of horizontal words realise the first layer. Conjugation
by a horizontal step gives a lift with conjugated derivative. -/
@[expose] public section
namespace QINilpotent.PaperII.Lifted
open Module Filter Topology Set
open scoped ContDiff

variable {G L V N : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [TopologicalSpace N] {π : N → G} {T : Set N} {A B : L →L[ℝ] L}

def directions (law : ContDiff ℝ ∞ e.product) (π : N → G) (T : Set N) : Submodule ℝ L where
  carrier := {y | ∀ l : L →L[ℝ] ℝ, Realised e π T (l.smulRight y)}
  zero_mem' := by
    intro l
    rw [show l.smulRight (0 : L) = 0 by ext; simp]
    exact .zero
  add_mem' := by
    intro x y a b l
    rw [show l.smulRight (x+y) = l.smulRight x + l.smulRight y by ext; simp [smul_add]]
    exact Realised.add law (a l) (b l)
  smul_mem' := by
    intro r x a l
    rw [show l.smulRight (r • x) = (r • l).smulRight x by
      ext z
      simp [smul_comm (l z) r,smul_smul]]
    exact a _

variable (S : Steps e i π T) (law : ContDiff ℝ ∞ e.product)

include S in
omit [IsTopologicalGroup G] in
theorem first (v : V) : i v ∈ directions law π T := by
  intro l
  let A := l.smulRight (i v)
  refine ⟨A,fun p => S.go v (l p.1,p.2),map_zero _,A.contDiff,A.hasFDerivAt,
    (S.cont v).comp ((l.continuous.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · intro n _
    simp [S.zero]
  · exact fun z n hn => ⟨S.stay v _ n hn,S.proj v _ n⟩

include S in
theorem conjugate (v : V) (t : ℝ) (y : L) (h : y ∈ directions law π T) :
    e.Ad (e.exp (t • i v)) y ∈ directions law π T := by
  intro l
  obtain ⟨f,b,hf,cf,df,cb,ob,mb⟩ := h l
  let R := e.Ad (e.exp (t • i v))
  refine ⟨R ∘ f,fun p => S.go v (-t,b (p.1,S.go v (t,p.2))),by simp [hf],
    R.contDiff.comp cf,?_,?_,?_,?_⟩
  · exact (R.hasFDerivAt.comp 0 df).congr_fderiv (by ext; simp [R])
  · exact (S.cont v).comp (continuous_const.prodMk (cb.comp (continuous_fst.prodMk
      ((S.cont v).comp (continuous_const.prodMk continuous_snd)))))
  · intro n hn
    simp only [ob _ (S.stay v t n hn),S.back]
  · intro z n hn
    obtain ⟨k,d⟩ := mb z _ (S.stay v t n hn)
    refine ⟨S.stay v (-t) _ k,?_⟩
    simp only [S.proj,d,Function.comp_apply,R,e.exp_Ad,neg_smul,e.neg,mul_assoc]

end QINilpotent.PaperII.Lifted
