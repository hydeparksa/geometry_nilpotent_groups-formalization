module

public import QINilpotent.PaperII.PlaneOrbit.Isotropy

/-! Factorisation near the identity and compact representatives for the enlarged plane. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}

include h

theorem principal_enlarged (b : OrthonormalBasis I ℝ U) (m : A ∈ operators M) :
    push A (d.enlarged b x) ∈ orbit M (d.enlarged b x) := by
  obtain ⟨B,k,C,l,rfl⟩ := d.torus.factors d.closed d.polar d.regular m
  exact ⟨_,k,by rw [push_mul,d.chamber_enlarged h b l]⟩

theorem compact_enlarged (b : OrthonormalBasis I ℝ U) :
    orbit M (d.enlarged b x) = orbit (K M) (d.enlarged b x) := by
  refine Subset.antisymm ?_ (image_mono (principal_mono (K_le M)))
  rintro _ ⟨A,a,rfl⟩
  let S := preserving (d.enlarged b x)
  obtain ⟨B,m,f⟩ := compact_lift d.torus d.closed d.polar d.regular S.isClosed_of_finiteDimensional
    (fun _ _ _ _ => preserves_mul)
    (fun _ z => push_le.mp (d.neutral_enlarged h b z).le)
    (fun _ z => push_le.mp (d.positive_enlarged h b z).le) a
  have k := principal_sub _ m
  have t := push_eq (operators_mul (mem_K.mp (adj_K k)).1 (principal_sub _ a)) f
  have e := congrArg (Orbit.push B) t
  rw [← push_mul,← mul_assoc,K_mul_adj k,one_mul] at e
  exact ⟨B,m,e.symm⟩

theorem near_enlarged (b : OrthonormalBasis I ℝ U) :
    ∀ᶠ A in 𝓝 1, A ∈ operators M →
    ∃ u, push A (d.enlarged b x) = d.translated b x u ∧ ∃ s : ℝ, A x = s • exp (d.lower u) x := by
  filter_upwards [local_triangular d.torus d.closed d.regular] with A r
  intro m
  obtain ⟨X,p,Y,q,Z,l,rfl⟩ := r m
  obtain ⟨u,rfl⟩ := d.lowering_rep p
  refine ⟨u,by rw [push_mul,d.positive_enlarged h b l,push_mul,d.neutral_enlarged h b q]; rfl,?_⟩
  obtain ⟨s,e⟩ := h.scalar (show exp Y x ∈ hSpace T μ from preserves_exp (preserves_neutral q) _ h.top)
  exact ⟨s,by rw [mul_apply_eq_comp,h.highest.exp_fixed l h.top,mul_apply_eq_comp,e,map_smul]⟩

end Data

end QINilpotent.PaperII.RankOne
