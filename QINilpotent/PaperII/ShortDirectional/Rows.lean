module

public import QINilpotent.PaperII.Gradient.System
public import QINilpotent.PaperII.Generic.Density

/-! A separated family of directional equations. Its symbol is the product of two linear forms. For the first form, a spanning analytic family suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open FiniteType
variable {V E F S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : Basis ι ℝ V) (w : Basis κ ℝ E) (x : S → V) (a : S → E)

noncomputable def entries (s : S) (p : κ × ι) := w.repr (a s) p.1 * v.repr (x s) p.2

theorem read (q : E →ₗ[ℝ] V →ₗ[ℝ] F) (s : S) :
    Projected.apply (entries v w x a) (fun p => q (w p.1) (v p.2)) s = q (a s) (x s) := by
  rw [Projected.apply,Fintype.sum_prod_type]
  simp only [entries,mul_smul,← Finset.smul_sum,← map_smul,← _root_.map_sum,Basis.sum_repr]
  conv_rhs => rw [← w.sum_repr (a s),_root_.map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply]

theorem symbol (ξ : ι → ℂ) (u : κ → ℂ) (s : S) :
    Projected.apply (entries v w x a) (fun p => u p.1 * ξ p.2) s =
      w.constr ℝ u (a s) * v.constr ℝ ξ (x s) := by
  let q : E →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
    LinearMap.compl₁₂ (LinearMap.mul ℝ ℂ) (w.constr ℝ u) (v.constr ℝ ξ)
  simpa only [q,LinearMap.compl₁₂_apply,Basis.constr_basis] using!
    read v w x a q s


theorem span_test {U : Type*} [AddCommGroup U] [Module ℝ U] {z : S → U}
    (d : Submodule.span ℝ (range z) = ⊤) {q : U →ₗ[ℝ] ℂ}
    (h : ∀ t, q (z t) = 0) : q = 0 := by
  have b : Submodule.span ℝ (range z) ≤ q.ker := Submodule.span_le.mpr <| by
    rintro _ ⟨t,rfl⟩
    exact h t
  rw [d] at b
  exact LinearMap.ext (fun _ => b Submodule.mem_top)

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ V]

theorem free (b : AnalyticOnNhd ℝ x univ) (d : Submodule.span ℝ (range x) = ⊤)
    (u : ∀ q : E →ₗ[ℝ] ℂ, Continuous (fun t => q (a t)))
    (f : Submodule.span ℝ (range a) = ⊤) : Projected.rankFree (entries v w x a) := by
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  intro ξ n y eq
  have g : ∃ t, v.constr ℝ ξ (x t) ≠ 0 := by
    by_contra! h
    apply n
    funext j
    simpa only [Basis.constr_basis,LinearMap.zero_apply,Pi.zero_apply] using
      LinearMap.congr_fun (span_test d h) (v j)
  obtain ⟨t,r⟩ := g
  have an : AnalyticOnNhd ℝ (fun t => v.constr ℝ ξ (x t)) univ := fun z h =>
    ((v.constr ℝ ξ).toContinuousLinearMap.analyticAt _).comp (b z h)
  have z : ∀ t, w.constr ℝ y (a t) = 0 := by
    have e : (fun t => w.constr ℝ y (a t)) = fun _ => 0 :=
      Continuous.ext_on (dense_of_ae (ChartPolynomial.nonzero addHaar an r)) (u _)
        continuous_const (fun t h => mul_eq_zero.mp
          ((symbol v w x a ξ y t).symm.trans (congrFun eq t)) |>.resolve_right h)
    exact congrFun e
  funext j
  simpa only [Basis.constr_basis,LinearMap.zero_apply,Pi.zero_apply] using
    LinearMap.congr_fun (span_test f z) (w j)

end QINilpotent.PaperII.ShortDirectional
