module

public import QINilpotent.PaperII.RankOne.Conjugation

/-! The extra exterior degree increases the required weight in the coefficient space. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}

namespace Data
variable (d : Data M D α U)

def equivariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : (V →L[ℝ] V) → Module.End ℝ E) (P : Submodule ℝ E) (k : ℕ) :
    Submodule ℝ (Alt U E k) where
  carrier := {f | (∀ r, f r ∈ P) ∧ ∀ A ∈ operators (Mstar M D), ∀ r,
    a A (f r) = f (d.change A ∘ r)}
  zero_mem' := ⟨fun _ => P.zero_mem,fun A _ _ => map_zero (a A)⟩
  add_mem' := by
    rintro f g ⟨p,h⟩ ⟨q,t⟩
    exact ⟨fun r => P.add_mem (p r) (q r),fun A m r =>
      (map_add (a A) _ _).trans (congrArg₂ (· + ·) (h A m r) (t A m r))⟩
  smul_mem' := by
    rintro s f ⟨p,h⟩
    exact ⟨fun r => P.smul_mem s (p r),fun A m r =>
      (map_smul (a A) s _).trans (congrArg (s • ·) (h A m r))⟩

noncomputable def space (ρ : Rep M W) (ν : T →ₗ[ℝ] ℝ) (k : ℕ) :=
  d.equivariant (fun A => (ρ.act A).toLinearMap) (weight (ρ.axis T) (ν + k • α)) k

noncomputable def X (ρ : Rep M W) : U →ₗ[ℝ] Module.End ℝ W :=
  (ContinuousLinearMap.coeLM ℝ).comp (ρ.d.toLinearMap.comp d.lower)

noncomputable def R (ρ : Rep M W) : U →ₗ[ℝ] Module.End ℝ W :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (ρ.d.toLinearMap.comp ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearEquiv.toLinearMap.comp
      d.lower))

theorem X_apply (ρ : Rep M W) (u : U) (w : W) : d.X ρ u w = ρ.d (d.lower u) w := rfl
theorem R_apply (ρ : Rep M W) (u : U) (w : W) : d.R ρ u w = ρ.d ((d.lower u)†) w := rfl

theorem commute (ρ : Rep M W) (u v : U) (w : W) : d.X ρ u (d.X ρ v w) = d.X ρ v (d.X ρ u w) := by
  have t := ρ.d_br d.closed (d.member u).1 (d.member v).1
  rw [d.reduced.commute d.toChamber (d.member u) (d.member v),map_zero,br_eq] at t
  exact DFunLike.congr_fun (sub_eq_zero.mp t.symm) w

theorem adj (ρ : Rep M W) : Adjoints (d.X ρ) (d.R ρ) := by
  intro u v w
  rw [d.X_apply,d.R_apply,ρ.d_adj,ContinuousLinearMap.adjoint_inner_right]

theorem X_change (ρ : Rep M W) (a : A ∈ operators (Mstar M D)) (u : U) (z : W) :
    d.X ρ (d.change A u) (ρ.act A z) = ρ.act A (d.X ρ u z) := by
  rw [d.X_apply,d.X_apply,d.lower_change a,
    ρ.d_rotate d.closed (mem_Mstar.mp a).1.orthogonal (d.member u).1]

theorem R_change (ρ : Rep M W) (a : A ∈ operators (Mstar M D)) (u : U) (z : W) :
    d.R ρ (d.change A u) (ρ.act A z) = ρ.act A (d.R ρ u z) := by
  rw [d.R_apply,d.R_apply,d.lower_change a,rot_adj,
    ρ.d_rotate d.closed (mem_Mstar.mp a).1.orthogonal (d.upper u).1]

end Data

end QINilpotent.PaperII.RankOne
