module

public import QINilpotent.PaperII.SymbolCohomologyTotal.Grading

/-! Restriction to the whole cohomology of the ideal, compatible with homogeneous inclusion. -/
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

namespace Total

omit [FiniteDimensional ℝ V]

theorem cycles_ambient (m : B ∈ cycles H ρ n) : B ∈ cycles H 0 n :=
  ⟨by rw [cap_zero,LinearMap.ker_zero];exact Submodule.mem_top,m.2⟩

theorem boundaries_ambient (m : B ∈ boundaries H ρ n) : B ∈ boundaries H 0 n := by
  obtain ⟨C,_,rfl⟩ := m
  exact ⟨C,by rw [cap_zero,LinearMap.ker_zero];exact Submodule.mem_top,rfl⟩

noncomputable def restrictClosed (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    closed H 0 n →ₗ[ℂ] closed H ρ n :=
  (LinearMap.id : End ℂ (Cochain L (n+1))).restrict (fun _ a =>
    (Submodule.mem_dualAnnihilator _).mpr fun _ b =>
      (Submodule.mem_dualAnnihilator _).mp a _ (boundaries_ambient b))

noncomputable def restrict (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    Cohomology H 0 n →ₗ[ℂ] Cohomology H ρ n :=
  (exacts H 0 n).mapQ (exacts H ρ n) (restrictClosed H ρ n)
    (fun l a => (exacts_iff (restrictClosed H ρ n l)).mpr fun B b =>
      (exacts_iff l).mp a B (cycles_ambient b))

theorem restrict_classOf (ρ : Dual ℂ (Vec V)) (l : closed H 0 n) :
    restrict H ρ n (classOf H 0 n l) = classOf H ρ n (restrictClosed H ρ n l) := rfl

theorem restrict_embed (ρ : Dual ℂ (Vec V)) (z : Classes H 0 n q) :
    restrict H ρ n (embed H 0 n q z) = embed H ρ n q (restriction H ρ n q z) := by
  obtain ⟨l,rfl⟩ := (coboundaries H 0 n q).mkQ_surjective z
  rfl

noncomputable def toIdeal (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Classes H 0 n q →ₗ[ℂ] Cohomology H ρ n :=
  (restrict H ρ n).comp (embed H 0 n q)

theorem toIdeal_apply (ρ : Dual ℂ (Vec V)) (z : Classes H 0 n q) :
    toIdeal H ρ n q z = embed H ρ n q (restriction H ρ n q z) := restrict_embed ρ z

theorem toIdeal_injOn (W : Set (Classes H 0 n q)) :
    InjOn (toIdeal H ρ n q) W ↔ InjOn (restriction H ρ n q) W := by
  simp only [InjOn,toIdeal_apply,(embed_injective H ρ n q).eq_iff]

end Total

end SymbolComplex.Cohom

end QINilpotent.PaperII
