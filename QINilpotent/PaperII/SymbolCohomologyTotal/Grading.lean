module

public import QINilpotent.PaperII.SymbolCohomologyTotal.Basic

/-! Projection to and inclusion of a homogeneous summand. -/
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

theorem cut_domain (q : ℕ) (m : B ∈ (capMap H ρ n).ker) :
    base (cut H _ q) B ∈ domain H ρ n q := by
  refine ⟨cut_mem H _ _,LinearMap.mem_ker.mpr ?_⟩
  cases q with
  | zero =>
    by_contra v
    obtain ⟨j,t,_⟩ := degree_con H (cut_mem H 0 B) (coord_cov H ρ) v
    omega
  | succ q => rw [← cut_cap,LinearMap.mem_ker.mp m,map_zero]

theorem cut_cycles (q : ℕ) (m : B ∈ cycles H ρ n) :
    base (cut H _ q) B ∈ cyclesC H ρ n q :=
  ⟨cut_domain q m.1,LinearMap.mem_ker.mpr (by rw [← cut_bd,LinearMap.mem_ker.mp m.2,map_zero])⟩

theorem cut_boundaries (q : ℕ) (m : B ∈ boundaries H ρ n) :
    base (cut H _ q) B ∈ boundariesC H ρ n q := by
  obtain ⟨C,h,rfl⟩ := m
  exact ⟨_,cut_domain q h,(cut_bd H q C).symm⟩

noncomputable def projectClosed (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    closed H ρ n →ₗ[ℂ] cocycles H ρ n q :=
  (LinearMap.id : End ℂ (Cochain L (n+1))).restrict (fun _ a =>
    (Submodule.mem_dualAnnihilator _).mpr fun _ b =>
      (Submodule.mem_dualAnnihilator _).mp a _ (boundaries_sub b))

noncomputable def grade (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Cohomology H ρ n →ₗ[ℂ] Classes H ρ n q :=
  (exacts H ρ n).mapQ (coboundaries H ρ n q) (projectClosed H ρ n q)
    (fun l a => (exact_iff (projectClosed H ρ n q l)).mpr fun B b =>
      (exacts_iff l).mp a B (cycles_sub b))

noncomputable def embedClosed (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    cocycles H ρ n q →ₗ[ℂ] closed H ρ n :=
  (base (cut H (n+1) q)).dualMap.restrict (fun _ a =>
    (Submodule.mem_dualAnnihilator _).mpr fun _ b =>
      (Submodule.mem_dualAnnihilator _).mp a _ (cut_boundaries q b))

noncomputable def embed (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Classes H ρ n q →ₗ[ℂ] Cohomology H ρ n :=
  (coboundaries H ρ n q).mapQ (exacts H ρ n) (embedClosed H ρ n q)
    (fun l a => (exacts_iff (embedClosed H ρ n q l)).mpr fun B b =>
      (exact_iff l).mp a (base (cut H _ q) B) (cut_cycles q b))

theorem grade_classOf (q : ℕ) (l : closed H ρ n) :
    grade H ρ n q (classOf H ρ n l) = cls H ρ n q (projectClosed H ρ n q l) := rfl

theorem embed_cls (l : cocycles H ρ n q) :
    embed H ρ n q (cls H ρ n q l) = classOf H ρ n (embedClosed H ρ n q l) := rfl

theorem grade_embed (z : Classes H ρ n q) : grade H ρ n q (embed H ρ n q z) = z := by
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n q).mkQ_surjective z
  rw [embed_cls,grade_classOf,equal_iff]
  intro B b
  exact congrArg l.val ((degree_cut H).mp b.1.1)

theorem grade_off (m : j ≠ q) (z : Classes H ρ n q) : grade H ρ n j (embed H ρ n q z) = 0 := by
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n q).mkQ_surjective z
  rw [embed_cls,grade_classOf,Cohom.zero_iff]
  intro B b
  change l.val (base (cut H _ q) B) = 0
  rw [cut_offC H b.1.1 m,map_zero]

theorem embed_injective (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Function.Injective (embed H ρ n q) :=
  Function.LeftInverse.injective (g := grade H ρ n q) grade_embed

end Total

end SymbolComplex.Cohom

end QINilpotent.PaperII
