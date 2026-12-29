module

public import QINilpotent.PaperII.SymbolComplexMetric.Bracket

/-! Finiteness of the absolute roots and generation of the order by simple roots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace ChamberC
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)

theorem difference (f : Spectrum K.hor) (v : β ∈ K.positiveRoots) :
    ∃ i j, f.wt i - f.wt j = β := by
  obtain ⟨_,X,n,a⟩ := v
  obtain ⟨i,u⟩ : ∃ i, dv H X (f.basis i) ≠ 0 := by
    by_contra! p
    exact n (dv_injective H (by rw [map_zero]; exact f.basis.ext p))
  obtain ⟨j,r⟩ : ∃ j, f.basis.coord j (dv H X (f.basis i)) ≠ 0 := by
    by_contra! p
    exact u (f.coord_ext (fun j => by rw [p,map_zero]))
  have z := (a.shift (f.eig i)).pair (f.coord j) r
  exact ⟨i,j,by rw [← z]; abel⟩

theorem finite_roots (K : ChamberC H ι) : K.positiveRoots.Finite := by
  obtain ⟨f⟩ := K.diagonal.frame
  refine (finite_range (fun ij : Fin (finrank ℂ (Vec V)) × Fin (finrank ℂ (Vec V)) => f.wt ij.1 - f.wt ij.2)).subset ?_
  intro β v
  obtain ⟨i,j,t⟩ := difference f v
  exact ⟨(i,j),t⟩

theorem root_induction (P : (ι → ℝ) → Prop) (s : ∀ β, K.Simple β → P β)
    (b : ∀ γ ∈ K.positiveRoots, ∀ δ ∈ K.positiveRoots,
      γ+δ ∈ K.positiveRoots → P γ → P δ → P (γ+δ)) (v : β ∈ K.positiveRoots) : P β := by
  classical
  by_contra u
  let T := K.finite_roots.toFinset.filter (fun x => ¬ P x)
  obtain ⟨a,t,m⟩ := Finset.exists_min_image T (fun x => x K.dir)
    ⟨β,Finset.mem_filter.mpr ⟨K.finite_roots.mem_toFinset.mpr v,u⟩⟩
  obtain ⟨r,z⟩ := Finset.mem_filter.mp t
  have q := K.finite_roots.mem_toFinset.mp r
  have y (x) (w : x ∈ K.positiveRoots) (l : x K.dir < a K.dir) : P x := by
    by_contra j
    exact l.not_ge (m x (Finset.mem_filter.mpr ⟨K.finite_roots.mem_toFinset.mpr w,j⟩))
  apply z
  apply s
  refine ⟨q,?_⟩
  rintro γ h δ k rfl
  exact z (b γ h δ k q (y _ h (lt_add_of_pos_right _ k.1))
    (y _ k (lt_add_of_pos_left _ h.1)))

theorem simple_cone (K : ChamberC H ι) : K.cone = AddSubmonoid.closure {β | K.Simple β} := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro β v
    exact root_induction (K := K) (fun x => x ∈ AddSubmonoid.closure {β | K.Simple β})
      (fun _ m => AddSubmonoid.subset_closure m)
      (fun _ _ _ _ _ a b => AddSubmonoid.add_mem _ a b) v
  refine AddSubmonoid.closure_le.mpr ?_
  exact fun _ t => AddSubmonoid.subset_closure t.1

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
