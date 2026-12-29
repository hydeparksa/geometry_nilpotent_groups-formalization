module

public import QINilpotent.PaperII.WallLine.Data

/-! Repeated root shifts on the wall. Once the full distance
between the endpoints has been travelled, only a vector starting at
the highest weight can survive. -/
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

theorem power_shift (a : X ∈ rootSpace G T α) (m : x ∈ hSpace T ν) (n : ℕ) :
    (X^n) x ∈ hSpace T (ν + (n : ℝ) • α) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_smul,one_smul,← add_assoc]
    exact root_shift (X := X) (x := (X^n) x) a ih

theorem down (l : X ∈ rootSpace G T (-α)) : X ∈ preserving (piece μ {α}) :=
  preserves (AddSubmonoid.subset_closure (mem_singleton α)) l

omit [FiniteDimensional ℝ V] in
theorem stays (p : X ∈ preserving E) (m : x ∈ E) (n : ℕ) : (X^n) x ∈ E := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ']; exact p _ ih

namespace Data
variable (d : Data G D μ α)
include d

theorem on_wall (h : x ∈ piece μ {α}) (m : x ∈ hSpace T ν) (z : x ≠ 0) :
    ν ∈ weights μ {α} := by
  by_contra v
  exact z (inner_self_eq_zero.mp ((off_face d.torus.toCommuting v m) _ h))

theorem stops (l : X ∈ rootSpace G T (-α)) (m : y ∈ hSpace T (mirror α μ)) : X y = 0 := by
  by_contra z
  have b := d.lower_bound (d.on_wall (down l _ (in_face d.bottom m)) (root_shift l m) z)
  rw [LinearMap.add_apply,mirror_value d.ne,LinearMap.neg_apply,coroot_value d.ne] at b
  linarith

theorem only_top (l : X ∈ rootSpace G T (-α)) (h : μ (coroot α) = n)
    (b : ν ∈ weights μ {α}) (m : x ∈ hSpace T ν) (z : (X^n) x ≠ 0) : ν = μ := by
  have bound := d.lower_bound (d.on_wall (stays (down l) (in_face b m) n)
    (power_shift l m n) z)
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.neg_apply,
    coroot_value d.ne] at bound
  obtain ⟨k,_,eq⟩ := d.index b
  rw [eq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,coroot_value d.ne] at bound
  have hk : (k : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rwa [hk,zero_smul,sub_zero] at eq

theorem last (u : UnitLowering G α X) (h : μ (coroot α) = n)
    (m : x ∈ hSpace T μ) (z : x ≠ 0) :
    (X^n) x ∈ hSpace T (mirror α μ) ∧ (X^n) x ≠ 0 := by
  obtain ⟨k,r,p,_⟩ := u.length d.toChamber d.ne (mem_hSpace.mp m (coroot α))
    (Wall.raise_zero d.toChamber d.highest d.node.1.1 u.1 m) z
  have e : k = n := by exact_mod_cast r.symm.trans h
  subst k
  refine ⟨?_,p⟩
  rw [mirror,h,sub_eq_add_neg]
  simpa only [smul_neg] using power_shift u.1 m n

end Data

end QINilpotent.PaperII.WallLine
