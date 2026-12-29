module

public import QINilpotent.PaperII.ShortRoot.Triangle

/-! A homogeneous tuple has a height in each slot. Only their sum shifts the weight required in the target representation. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}


namespace Parameters
variable (d : Parameters M D α U)

def equivariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : (V →L[ℝ] V) → Module.End ℝ E) (P : ℕ → Submodule ℝ E) (k : ℕ) :
    Submodule ℝ (Alt U E k) where
  carrier := {f | (∀ r : Fin k → ℕ, ∀ v, (∀ j, v j ∈ d.band (r j)) → f v ∈ P (∑ j, r j)) ∧
    ∀ A ∈ operators (Mstar M D), ∀ v, a A (f v) = f (d.change A ∘ v)}
  zero_mem' := ⟨fun _ _ _ => Submodule.zero_mem _,fun A _ _ => map_zero (a A)⟩
  add_mem' := by
    rintro f g ⟨p,h⟩ ⟨q,t⟩
    exact ⟨fun r v b => Submodule.add_mem _ (p r v b) (q r v b),fun A m v =>
      (map_add (a A) _ _).trans (congrArg₂ (· + ·) (h A m v) (t A m v))⟩
  smul_mem' := by
    rintro s f ⟨p,h⟩
    exact ⟨fun r v b => Submodule.smul_mem _ s (p r v b),fun A m v =>
      (map_smul (a A) s _).trans (congrArg (s • ·) (h A m v))⟩

noncomputable def space (ρ : Rep M W) (ν : T →ₗ[ℝ] ℝ) (k : ℕ) :=
  d.equivariant (fun A => (ρ.act A).toLinearMap)
    (fun t => weight (ρ.axis T) (ν + t • α)) k

variable [FiniteDimensional ℝ U] {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem vanish_on_bands {g : Alt U E k}
    (p : ∀ r : Fin k → ℕ, (∀ j, 0 < r j) → ∀ v, (∀ j, v j ∈ d.band (r j)) → g v = 0) :
    g = 0 := by
  obtain ⟨b,r,h⟩ := d.basis
  apply Exterior.smaller b r
  intro u _
  exact p (r ∘ u) (fun j => (h _).1) _ (fun j => (h _).2)

theorem on_bands {g : Alt U E k} {P : Submodule ℝ E}
    (p : ∀ r : Fin k → ℕ, ∀ v, (∀ j, v j ∈ d.band (r j)) → g v ∈ P)
    (v : Fin k → U) : g v ∈ P := by
  have t : P.mkQ.compAlternatingMap g = 0 :=
    d.vanish_on_bands (fun r _ u h => (Submodule.Quotient.mk_eq_zero P).mpr (p r u h))
  exact (Submodule.Quotient.mk_eq_zero P).mp (DFunLike.congr_fun t v)

end Parameters

end QINilpotent.PaperII.Short
