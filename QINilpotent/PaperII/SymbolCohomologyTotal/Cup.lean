module

public import QINilpotent.PaperII.SymbolCohomologyTotal.Restriction
public import QINilpotent.PaperII.SymbolCohomologyTotal.Sum

/-! Exterior multiplication by a horizontal covector on the full cohomology. -/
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

theorem cap_cycles (ρ : Dual ℂ (Vec V)) (d : C ∈ cycles H 0 (n+1)) :
    capMap H ρ (n+1) C ∈ cycles H 0 n := by
  refine ⟨by rw [cap_zero,LinearMap.ker_zero];exact Submodule.mem_top,?_⟩
  have b := con_bd H ρ C
  rw [LinearMap.mem_ker.mp d.2,map_zero,zero_add] at b
  exact b

theorem cap_boundaries (ρ : Dual ℂ (Vec V)) (d : C ∈ boundaries H 0 (n+1)) :
    capMap H ρ (n+1) C ∈ boundaries H 0 n := by
  obtain ⟨B,h,rfl⟩ := d
  exact ⟨-capMap H ρ _ B,by rw [cap_zero,LinearMap.ker_zero];exact Submodule.mem_top,
    by rw [map_neg];exact (eq_neg_of_add_eq_zero_left (con_bd H ρ B)).symm⟩

noncomputable def cupClosed (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    closed H 0 n →ₗ[ℂ] closed H 0 (n+1) :=
  (capMap H ρ (n+1)).dualMap.restrict (fun _ a =>
    (Submodule.mem_dualAnnihilator _).mpr fun _ b =>
      (Submodule.mem_dualAnnihilator _).mp a _ (cap_boundaries ρ b))

noncomputable def cup (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    Cohomology H 0 n →ₗ[ℂ] Cohomology H 0 (n+1) :=
  (exacts H 0 n).mapQ (exacts H 0 (n+1)) (cupClosed H ρ n)
    (fun l a => (exacts_iff (cupClosed H ρ n l)).mpr fun B b =>
      (exacts_iff l).mp a (capMap H ρ _ B) (cap_cycles ρ b))

theorem cup_classOf (ρ : Dual ℂ (Vec V)) (l : closed H 0 n) :
    cup H ρ n (classOf H 0 n l) = classOf H 0 (n+1) (cupClosed H ρ n l) := rfl

theorem cup_embed (ρ : Dual ℂ (Vec V)) (z : Classes H 0 n q) :
    cup H ρ n (embed H 0 n q z) = embed H 0 (n+1) (q+1) (product H ρ n q z) := by
  obtain ⟨l,rfl⟩ := (coboundaries H 0 n q).mkQ_surjective z
  rw [embed_cls,cup_classOf,product,LinearMap.comp_apply,restriction,wedgeBy,Pull.on_class,
    Pull.on_class,embed_cls]
  apply congrArg (classOf H 0 (n+1))
  apply Subtype.ext
  exact LinearMap.ext (fun B => congrArg l.val (cut_cap H ρ q B))

noncomputable def multiply (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Classes H 0 n q →ₗ[ℂ] Cohomology H 0 (n+1) :=
  (cup H ρ n).comp (embed H 0 n q)

theorem multiply_apply (ρ : Dual ℂ (Vec V)) (z : Classes H 0 n q) :
    multiply H ρ n q z = embed H 0 (n+1) (q+1) (product H ρ n q z) := cup_embed ρ z

theorem multiply_injOn (W : Set (Classes H 0 n q)) :
    InjOn (multiply H ρ n q) W ↔ InjOn (product H ρ n q) W := by
  simp only [InjOn,multiply_apply,(embed_injective H 0 (n+1) (q+1)).eq_iff]

end Total

end SymbolComplex.Cohom

end QINilpotent.PaperII
