module

public import QINilpotent.PaperII.Planes.Comparison

/-! The transition determinants are reciprocal on the image.
On any lifted line they are polynomials, hence constant. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    (p : Good H K f A) (q : Good H K f B)

noncomputable def Good.jac (B : E →ₗ[ℝ] V) (y : G) := (B.comp (p.frame y)).det

theorem Good.inverse [FiniteDimensional ℝ E] (m : n ∈ range f) :
    p.jac B (p.proj n) * q.jac A (q.proj n) = 1 := by
  have t : (A.comp (q.frame (q.proj n))).comp (B.comp (p.frame (p.proj n))) = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply,← p.compare q m,p.left,LinearMap.id_apply]
  rw [Good.jac,Good.jac,mul_comm,← LinearMap.det_comp,t,LinearMap.det_id]

theorem Good.jac_line {γ : ℝ → N} (h : PolynomialMap (d.exp.symm ∘ γ)) (B : E →ₗ[ℝ] V) :
    PolynomialMap (fun t => p.jac B (p.proj (γ t))) := by
  have l := h.map (d.logHom e p.proj p.graph.graded.cont).toLinearMap
  have w : PolynomialMap (fun t => p.frame (p.proj (γ t))) := by
    have r := (show PolynomialMap (p.frame ∘ e.exp) from p.polynomial).comp l
    simpa only [Function.comp_def,ContinuousLinearMap.coe_coe,d.exp_logHom,
      d.exp.apply_symm_apply] using! r
  exact (w.map (LinearMap.llcomp ℝ V E V B)).det

include q in
theorem Good.jac_eq [FiniteDimensional ℝ E] (y : G) : p.jac B y = p.jac B 1 := by
  apply H.generates.constant (f := p.jac B) _ y
  intro v z
  obtain ⟨x,hx⟩ := p.global.onto z
  change p.proj (f x) = z at hx
  obtain ⟨Φ,h,w⟩ := p.global.flows v
  have t : PolynomialMap (d.exp.symm ∘ fun r : ℝ => Φ (r,f x)) := by
    simpa only [Function.comp_def,d.exp.apply_symm_apply] using!
      h.poly.comp ((PolynomialMap.const (d.exp.symm (f x))).pair
        (PolynomialMap.identity (E := ℝ)))
  have u := constant (p.jac_line t B) (q.jac_line t A)
    (fun r => p.inverse q (w r (f x) (mem_range_self _))) 1
  change p.jac B (p.proj (Φ (1,f x))) = p.jac B (p.proj (Φ (0,f x))) at u
  rw [h.proj,h.zero,hx,one_smul] at u
  exact u

end QINilpotent.PaperII.Planes
