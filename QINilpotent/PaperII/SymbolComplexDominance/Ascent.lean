module

public import QINilpotent.PaperII.SymbolComplexDominance.Lower

/-! Selecting a highest weight above any given homology weight. -/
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
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
namespace ChamberC

theorem At.shift_class (m : K.At σ X') (v : Eig (K.modl R) θ u₁) :
    Eig (K.modl R) (θ+σ) (dm R X' u₁) := by
  intro t
  have b := (diffM (closed_full H) R.ρ).leibnizC (K.in_alg t)
    (mem_algebra (closed_full H) m.1) u₁
  change K.modl R t (dm R X' u₁) =
    dm R X' (K.modl R t u₁) + dm R (K.adj t X') u₁ at b
  rw [b,v t,m.2 t,map_smul,map_smul,LinearMap.smul_apply,← add_smul,Pi.add_apply,Complex.ofReal_add]

theorem class_weights_finite (K : ChamberC H ι) (R : Cohomology H n q M)
    (p : PolarGroup (fullGroup H.horizontal)) :
    {γ | ∃ u ≠ 0, Eig (K.modl R) γ u}.Finite := by
  obtain ⟨P⟩ := projection p (kernel_stable H n)
  obtain ⟨f⟩ := K.modl_spectrum R P
  refine (finite_range f.wt).subset ?_
  rintro γ ⟨u,n,t⟩
  obtain ⟨j,s⟩ : ∃ j, f.basis.coord j u ≠ 0 := by
    by_contra! h
    exact n (f.coord_ext (fun j => by rw [h,map_zero]))
  exact ⟨_,(t.pair (f.coord j) s).symm⟩

theorem ascent (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)
    (u : Eig (K.modl R) σ u₁) (v : u₁ ≠ 0) :
    ∃ γ, γ-σ ∈ K.cone ∧ ∃ x ≠ 0, K.Summit R γ x := by
  classical
  have b := (K.class_weights_finite R p).inter_of_left {γ | γ-σ ∈ K.cone}
  obtain ⟨γ,t,m⟩ := Finset.exists_max_image b.toFinset (fun γ => γ K.dir)
    ⟨σ,b.mem_toFinset.mpr ⟨⟨u₁,v,u⟩,show σ-σ ∈ K.cone by rw [sub_self];exact zero_mem _⟩⟩
  obtain ⟨⟨x,n,w⟩,d⟩ := b.mem_toFinset.mp t
  refine ⟨γ,d,x,n,w,?_⟩
  intro β X a l
  by_contra z
  have r : β ∈ K.positiveRoots := ⟨l,_,starOp_ne (fun u =>
    z (by rw [u,map_zero,LinearMap.zero_apply])),a.star p h⟩
  have e : (γ+β)-σ ∈ K.cone := by
    rw [show (γ+β)-σ = (γ-σ)+β by abel]
    exact K.cone.add_mem d (AddSubmonoid.subset_closure r)
  have f := m _ (b.mem_toFinset.mpr ⟨⟨_,z,a.shift_class w⟩,e⟩)
  exact f.not_gt (lt_add_of_pos_right _ l)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
