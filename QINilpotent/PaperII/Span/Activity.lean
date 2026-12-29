module

public import QINilpotent.PaperII.Span.Lower

/-! A positive root is active at a highest weight when the
corresponding lowering acts non-trivially. The norm formula makes
this independent of both non-zero choices. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

structure Chamber (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Prop where
  torus : Torus G T
  closed : ClosedGroup G
  polar : PolarGroup G
  regular : Regular G D

def positive (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) :=
  {α : T →ₗ[ℝ] ℝ | 0 < α D ∧ -α ∈ adjointWeights G T}

def active (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) :=
  {α ∈ positive G D | 0 < μ (sharp T α)}

def Dominant (G : Subgroup (V ≃ₗ[ℝ] V)) (D H : T) :=
  ∀ α ∈ positive G D, 0 ≤ α H

theorem Chamber.finite (c : Chamber G D) : (positive G D).Finite :=
  ((c.torus.finite_adjoint c.closed).image Neg.neg).subset fun α h =>
    ⟨-α,h.2,neg_neg _⟩

theorem Chamber.nonneg (c : Chamber G D) (u : Highest G D μ) (a : α ∈ positive G D) :
    0 ≤ μ (sharp T α) := by
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp a.2
  obtain ⟨x,m,k⟩ := mem_weights.mp u.occurs
  have q := (c.torus.red_norm c.closed c.polar a.1 h m (fun _ z => u.kills z m)).2
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left (q ▸ sq_nonneg ‖X x‖) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr k)))
    (frob_pos n)

theorem Chamber.kill (c : Chamber G D) (u : Highest G D μ)
    (a : α ∈ positive G D) (b : α ∉ active G D μ)
    (h : X ∈ rootSpace G T (-α)) (m : x ∈ hSpace T μ) : X x = 0 := by
  have z := (c.nonneg u a).eq_of_not_lt (fun p => b ⟨a,p⟩)
  have q := (c.torus.red_norm c.closed c.polar a.1 h m (fun _ t => u.kills t m)).2
  rw [← z,mul_zero,zero_mul] at q
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp q)

theorem Chamber.move (c : Chamber G D) (u : Highest G D μ)
    (a : α ∈ active G D μ) (h : X ∈ rootSpace G T (-α)) (n : X ≠ 0)
    (m : x ∈ hSpace T μ) (k : x ≠ 0) : X x ≠ 0 := by
  have q := (c.torus.red_norm c.closed c.polar a.1.1 h m (fun _ t => u.kills t m)).2
  intro z
  rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at q
  exact (mul_pos (mul_pos (frob_pos n) a.2)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr k))).ne q

theorem Chamber.independent (c : Chamber G D) (u : Highest G D μ)
    (a : α ∈ active G D μ) (h : X ∈ rootSpace G T (-α)) (n : X ≠ 0)
    (m : x ∈ hSpace T μ) (k : x ≠ 0) : LinearIndependent ℝ ![X x,x] := by
  refine linearIndependent_fin2.mpr ⟨k,fun r eq => ?_⟩
  have p := (hSpace T μ).smul_mem r m
  rw [show r • x = X x from eq] at p
  have e := weight_unique (root_shift h m) p (c.move u a h n m k)
  have z : α = 0 := neg_eq_zero.mp (add_eq_left.mp e)
  exact a.1.1.ne (by rw [z,LinearMap.zero_apply])

end QINilpotent.PaperII.Span
