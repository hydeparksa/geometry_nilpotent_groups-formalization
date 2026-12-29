module

public import QINilpotent.PaperI.CutTwist.Conclusion

/-! The first derivative graph transforms continuously by the adjoint action. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable {x : E} {d : L →ₗ[ℝ] E}

def Graph (S : Action G E) (e : ExpChart G L) (x : E) (d : L →ₗ[ℝ] E) : Prop :=
  ∀ a, S.HasD e a x (d a)

noncomputable def moved (S : Action G E) (e : ExpChart G L) (d : L →ₗ[ℝ] E)
    (a : L) (g : G) := S.T g (d (e.Ad g⁻¹ a))

theorem Graph.shift (h : S.Graph e x d) (a : L) (g : G) :
    S.HasD e a (S.T g x) (S.moved e d a g) := by
  have he (t : ℝ) : S.T (e.exp (t • a)) (S.T g x) =
      S.T g (S.T (e.exp (t • e.Ad g⁻¹ a)) x) := by
    rw [← S.mul,← S.mul,← map_smul (e.Ad g⁻¹),e.exp_Ad,inv_inv,← mul_assoc,mul_inv_cancel_left]
  unfold HasD
  simp_rw [he]
  exact (S.T g).hasFDerivAt.comp_hasDerivAt 0 (h _)

omit [IsTopologicalGroup G] in
theorem Strong.joint (h : S.Strong) {f : G → E} (hf : Continuous f) :
    Continuous (fun g => S.T g (f g)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ha := ((h (f z)).tendsto z).dist (tendsto_const_nhds (x := S.T z (f z)))
  have hb := (hf.tendsto z).dist (tendsto_const_nhds (x := f z))
  apply squeeze_zero (fun g => dist_nonneg) _ (by simpa only [dist_self,add_zero] using hb.add ha)
  intro g
  apply (dist_triangle _ (S.T g (f z)) _).trans
  rw [dist_eq_norm,← map_sub,S.norm,← dist_eq_norm]

theorem Strong.moved_cont [FiniteDimensional ℝ L] (h : S.Strong) (a : L) :
    Continuous (S.moved e d a) := by
  have hc : Continuous (fun g : G => e.Ad g⁻¹ a) := by
    have hh := e.exp.symm.continuous.comp
      ((continuous_inv.mul (continuous_const (y := e.exp a))).mul continuous_id)
    exact (show (fun g : G => e.Ad g⁻¹ a) =
      e.exp.symm ∘ (fun g : G => g⁻¹ * e.exp a * g) from funext fun g => by
        apply e.exp.injective
        simp [e.exp_Ad]) ▸ hh
  exact h.joint (d.continuous_of_finiteDimensional.comp hc)

end Action

end QINilpotent.PaperI.Cuts
