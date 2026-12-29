module

public import QINilpotent.PaperII.SymbolCohomologyTotal.Theorem

/-! The complex derived algebra and the vacuous case of exterior degree zero. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
namespace Manuscript

theorem derived_complex (A : Subgroup (V ≃ₗ[ℝ] V)) :
    semisimpleC A = Submodule.span ℂ {Z | ∃ X ∈ algebraC A, ∃ Y ∈ algebraC A, comm V X Y = Z} := by
  let S := Submodule.span ℂ {Z | ∃ X ∈ algebraC A, ∃ Y ∈ algebraC A, comm V X Y = Z}
  apply le_antisymm
  · intro Z h
    refine sub_induction (motive := fun Z => Z ∈ S) h ?_ (fun _ _ => S.add_mem)
      (fun r _ => S.smul_mem r)
    intro X v
    unfold derived at v
    induction v using Submodule.span_induction with
    | mem _ w =>
      obtain ⟨A,a,B,b,rfl⟩ := w
      exact Submodule.subset_span ⟨_,mem_inc.mpr a,_,mem_inc.mpr b,
        by rw [comm,base₂_inc,base_inc]⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul t _ _ a => rw [map_smul]; exact S.smul_of_tower_mem t a
  apply Submodule.span_le.mpr
  rintro _ ⟨X,x,Y,y,rfl⟩
  exact mem_map₂ (b := br) (fun _ _ a b => mem_derived a b) x y

theorem scalar_chains_fixed (m : X ∈ algebraC (fullGroup H.horizontal)) : dc H 0 X = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply chains_top
  intro v
  have t (A : L →L[ℝ] L) : pushChain A _ (simple v) = simple v := by
    exact congrArg Forms.simple (show A ∘ v = v from funext fun j => j.elim0)
  rw [LinearMap.mem_ker]
  refine sub_induction (motive := fun Z => dc H 0 Z (inc (simple v)) = 0) m ?_ ?_ ?_
  · intro A a
    rw [dc,Diff.dc_inc,base_inc]
    have w := (diffC H 0).atZero a (simple v)
    simp only [actC,t] at w
    have z : Tangent (fun _ => simple v) 0 := by
      intro l
      rw [map_zero]
      exact hasDerivAt_const _ _
    rw [w.unique z,map_zero]
  · intro x y a b
    rw [map_add,LinearMap.add_apply,a,b,add_zero]
  intro r x a
  rw [map_smul,LinearMap.smul_apply,a,smul_zero]

/-- Every scalar cochain is fixed, so the nontriviality condition cannot hold in degree zero. -/
theorem exterior_zero (m : X ∈ semisimpleC (fullGroup H.horizontal)) (l : Cochain L 0) :
    -(l.comp (dc H 0 X)) = 0 := by
  rw [scalar_chains_fixed (mem_algebra (closed_full H) m),LinearMap.comp_zero,neg_zero]

end Manuscript

end SymbolComplex.Cohom

end QINilpotent.PaperII
