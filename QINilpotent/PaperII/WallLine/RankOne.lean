module

public import QINilpotent.PaperII.WallLine.Power

/-! The last power after orthogonal projection is the
rank-one operator linking the two ends of the wall. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Data G D μ α}

namespace Data
variable (d : Data G D μ α)
include d

theorem unit_top : ∃ x ∈ hSpace T μ, ‖x‖ = 1 := by
  obtain ⟨x,m,z⟩ := mem_weights.mp d.highest.occurs
  refine ⟨‖x‖⁻¹ • x,Submodule.smul_mem _ _ m,?_⟩
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]

theorem formula (l : X ∈ rootSpace G T (-α)) (h : μ (coroot α) = n)
    (m : x ∈ hSpace T μ) (z : ‖x‖ = 1) (b : y ∈ piece μ {α}) :
    (X^n) y = ⟪x,y⟫ • (X^n) x := by
  have t := line_eq m (norm_ne_zero_iff.mp (by rw [z]; exact one_ne_zero)) d.line
  refine face_induction (motive := fun v => (X^n) v = ⟪x,v⟫ • (X^n) x) b ?_
    (by simp) ?_
  · intro ν a v u
    by_cases e : ν = μ
    · rw [e,t] at u
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp u
      rw [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,z,one_pow,mul_one]
    rw [d.torus.orthogonal (Ne.symm e) m u,zero_smul]
    exact Classical.byContradiction fun k => e (d.only_top l h a u k)
  intro v w f g
  rw [map_add,f,g,inner_add_right,add_smul]

theorem rank_one (l : X ∈ rootSpace G T (-α)) (h : μ (coroot α) = n)
    (m : x ∈ hSpace T μ) (z : ‖x‖ = 1) (v : V) :
    (X^n) ((piece μ {α}).starProjection v) = ⟪x,v⟫ • (X^n) x := by
  rw [d.formula l h m z (Submodule.starProjection_apply_mem _ v)]
  have t := (Submodule.sub_starProjection_mem_orthogonal v) x
    (start_le μ {α} m)
  rw [inner_sub_right,sub_eq_zero] at t
  rw [t]

end Data

end QINilpotent.PaperII.WallLine
