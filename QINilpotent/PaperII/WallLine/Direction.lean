module

public import QINilpotent.PaperII.WallLine.Maximum

/-! The directed normaliser preserves both extreme weights
by their order, and hence preserves their difference. -/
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

theorem order (b : ν ∈ weights μ {α}) (p : 0 < α H) :
    (μ H ≤ ν H → ν = μ) ∧ (ν H ≤ mirror α μ H → ν = mirror α μ) ∧
      mirror α μ H ≤ ν H ∧ ν H ≤ μ H := by
  obtain ⟨k,h,rfl⟩ := d.index b
  rw [mirror,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.le
  have t := mul_le_mul_of_nonneg_right h p.le
  refine ⟨?_,?_,by linarith,by linarith⟩
  · intro a
    have e : (k : ℝ) = 0 := (mul_eq_zero.mp (show (k : ℝ) * α H = 0 by linarith)).resolve_right p.ne'
    rw [e,zero_smul,sub_zero]
  intro a
  have e : (k : ℝ) = μ (coroot α) := mul_right_cancel₀ p.ne' (by linarith)
  rw [e]

theorem transport (a : A ∈ operators (Face.stabiliser G (piece μ {α})))
    (t : Normalises G T A) (b : ν ∈ weights μ {α}) : t.twist ν ∈ weights μ {α} := by
  obtain ⟨x,m,n⟩ := mem_weights.mp b.1
  apply d.on_wall ((member.mp a).2 _ (in_face b m)) (t.horizontal m)
  exact norm_ne_zero_iff.mp
    (by rw [orthogonal_norm (mem_K.mp t.orthogonal).2]; exact norm_ne_zero_iff.mpr n)

theorem direction (a : A ∈ operators (Face.stabiliser G (piece μ {α})))
    (t : Normalises G T A) (p : 0 < α (t.onT D)) :
    t.twist μ = μ ∧ t.twist α = α := by
  have u := d.first {α}
  have top := (d.order (d.transport (adj_mem_stab a) t.adjoint u) d.node.1.1).2.2.2
  have bot := (d.order (d.transport (adj_mem_stab a) t.adjoint d.bottom) d.node.1.1).2.2.1
  rw [t.adj_twist] at top bot
  have e := (d.order (d.transport a t u) p).1 (by rw [t.twist_onT]; exact top)
  have f := (d.order (d.transport a t d.bottom) p).2.1 (by rw [t.twist_onT]; exact bot)
  refine ⟨e,?_⟩
  have eq : t.twist (mirror α μ) = t.twist μ - μ (coroot α) • t.twist α := rfl
  rw [f,e,mirror] at eq
  exact smul_right_injective _ d.pos.ne' (sub_right_inj.mp eq.symm)

theorem rotate (t : Normalises G T A) (h : t.twist α = α) (u : UnitLowering G α X) :
    UnitLowering G α (rot A X) := by
  refine ⟨?_,?_⟩
  · have eq : t.twist (-α) = -α := congrArg Neg.neg h
    exact eq ▸ t.root d.closed u.1
  rw [dot,LinearMap.smul_apply,LinearMap.smul_apply,rot_isometry t.orthogonal]
  exact u.2

end Data

end QINilpotent.PaperII.WallLine
