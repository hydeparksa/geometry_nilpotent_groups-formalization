module

public import QINilpotent.PaperII.Integration.Congruence
public import QINilpotent.Common.Polynomial.Primitive
public import QINilpotent.PaperII.ChartPolynomial.Frame

/-! Successive integration modulo the central filtration. Each
primitive improves the error by one step, so the last polynomial
solves the equation on the entire real line. -/
@[expose] public section
namespace QINilpotent.PaperII.Integration
open Module Filter Topology Set
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    {x y u v : L} {j : ℕ}
    [FiniteDimensional ℝ L]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {a : E × ℝ → L} {b : E → L}

include C

omit [FiniteDimensional ℝ E] in
theorem frame {f : E × ℝ → L} (p : PolynomialMap f) (q : PolynomialMap a) :
    PolynomialMap (fun x => e.psi (f x) (a x)) := by
  simp_rw [C.psi_series]
  have z := (PolynomialMap.const (1 : L →L[ℝ] L)).sub ((ChartPolynomial.dexp C).comp p)
  exact .sum _ fun n _ => (z.pow n).bilinear q (ContinuousLinearMap.coeLM ℝ)

theorem improve (p : PolynomialMap a) (q : PolynomialMap b) (j : ℕ) :
    ∃ (f d : E × ℝ → L), PolynomialMap f ∧ (∀ x, f (x,0) = b x) ∧
      (∀ x t, HasDerivAt (fun s => f (x,s)) (d (x,t)) t) ∧
      ∀ x t, d (x,t) - e.psi (f (x,t)) (a (x,t)) ∈ C.stage j := by
  induction j with
  | zero =>
    exact ⟨_,fun _ => 0,q.comp (PolynomialMap.linear (LinearMap.fst ℝ E ℝ)),
      fun _ => rfl,fun x t => hasDerivAt_const t (b x),by simp [C.start]⟩
  | succ j ih =>
    obtain ⟨f,d,hf,of',df,h⟩ := ih
    obtain ⟨g,hg,og,dg⟩ := (frame C hf p).primitive q
    refine ⟨g,fun z => e.psi (f z) (a z),hg,og,dg,fun x t => ?_⟩
    have r := derivative_mem_submodule (fun s => (df x s).fun_sub (dg x s)) (h x) t
    simp only [of',og,sub_self,sub_zero] at r
    exact psi C r _

theorem solve (p : PolynomialMap a) (q : PolynomialMap b) :
    ∃ f : E × ℝ → L, PolynomialMap f ∧ (∀ x, f (x,0) = b x) ∧
      ∀ x t, HasDerivAt (fun s => f (x,s)) (e.psi (f (x,t)) (a (x,t))) t := by
  obtain ⟨f,d,hf,o,df,h⟩ := improve C p q c
  refine ⟨f,hf,o,fun x t => ?_⟩
  have r := h x t
  rw [C.stop,Submodule.mem_bot,sub_eq_zero] at r
  rw [← r]
  exact df x t

end QINilpotent.PaperII.Integration
