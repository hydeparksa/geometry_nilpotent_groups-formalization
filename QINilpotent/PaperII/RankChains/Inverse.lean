module

public import QINilpotent.PaperII.RankChains.Cartan

/-! An equivariant partial inverse in a representation compatible with transposes. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}



open scoped Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem partial_inverse (p : PolarGroup M) (ρ : Rep M W) (f : W →ₗ[ℝ] E)
    (a : (V →L[ℝ] V) → Module.End ℝ E)
    (e : ∀ X ∈ operators M, ∀ z, f (ρ.act X z) = a X (f z)) :
    ∃ g : E →ₗ[ℝ] W, (∀ y ∈ LinearMap.range f, f (g y) = y) ∧
      ∀ X ∈ operators M, ∀ y ∈ LinearMap.range f, g (a X y) = ρ.act X (g y) := by
  let S := (LinearMap.ker f)ᗮ
  have inv : Invariant ρ (LinearMap.ker f) := by
    intro X h z hz
    rw [LinearMap.mem_ker,e X h,LinearMap.mem_ker.mp hz,map_zero]
  have k : LinearMap.ker (f.domRestrict S) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    exact Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp z.property z.val h))
  obtain ⟨g,b⟩ := LinearMap.exists_leftInverse_of_injective _ k
  have id (z : W) (h : z ∈ S) : (g (f z)).val = z :=
    congrArg Subtype.val (LinearMap.congr_fun b ⟨z,h⟩)
  have right : ∀ y ∈ LinearMap.range f, f (g y).val = y := by
    rintro _ ⟨z,rfl⟩
    have hz : z ∈ LinearMap.ker f ⊔ S := by
      rw [show LinearMap.ker f ⊔ S = ⊤ from Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,LinearMap.mem_ker.mp hu,zero_add,id v hv]
  refine ⟨S.subtype.comp g,right,?_⟩
  intro X hx y hy
  change (g (a X y)).val = ρ.act X (g y).val
  have t := id _ (inv.orthogonal p hx _ (g y).property)
  rw [e X hx,right y hy] at t
  exact t

end QINilpotent.PaperII.RankOne
