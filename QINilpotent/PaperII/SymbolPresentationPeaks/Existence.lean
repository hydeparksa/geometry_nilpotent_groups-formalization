module

public import QINilpotent.PaperII.SymbolPresentationPeaks.Invariant

/-! Every nonzero submodule contains a highest vector. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {j k r q : ℕ}
    {u v : V}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {x y : Vec V} {s : ℂ}

variable (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    {S : Submodule ℂ (Vec M)}

include p

theorem summit_exists (K : ChamberC H ι) (R : Cohomology H 1 q M)
    (a : ∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ u ∈ S, dm R X u ∈ S)
    (n : S ≠ ⊥) : ∃ θ u, u ∈ S ∧ u ≠ 0 ∧ K.Summit R θ u := by
  classical
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  obtain ⟨f⟩ := K.modl_spectrum R P
  let Z := {θ | ∃ u ∈ S, u ≠ 0 ∧ Eig (K.modl R) θ u}
  have z : Z.Finite := (K.class_weights_finite R p).subset fun _ ⟨u,_,d,w⟩ => ⟨u,d,w⟩
  have v : Z.Nonempty := by
    obtain ⟨u,m,d⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    by_contra h
    apply d
    refine (Submodule.mem_bot ℂ).mp (f.extract S (fun t => a _ (K.mem t)) m ⊥ ?_)
    intro θ x u t
    rw [Submodule.mem_bot]
    exact of_not_not fun l => h ⟨θ,x,u,l,t⟩
  obtain ⟨θ,m,max⟩ := Finset.exists_max_image z.toFinset (fun τ => τ K.dir)
    ⟨v.choose,z.mem_toFinset.mpr v.choose_spec⟩
  obtain ⟨u,k,d,t⟩ := z.mem_toFinset.mp m
  refine ⟨θ,u,k,d,t,?_⟩
  intro σ X w u₀
  by_contra c
  have l := max _ (z.mem_toFinset.mpr ⟨_,a _ w.1 _ k,c,w.shift_class t⟩)
  exact l.not_gt (lt_add_of_pos_right _ u₀)

theorem summit_outside (K : ChamberC H ι) (R : Cohomology H 1 q M)
    (a : ∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ u ∈ S, dm R X u ∈ S)
    (n : S ≠ ⊤) : ∃ θ u, u ∉ S ∧ u ≠ 0 ∧ K.Summit R θ u := by
  obtain ⟨θ,u,m,d,t⟩ := summit_exists p K R (fun _ z _ l => orth_stable p R a z l)
    ((euclid M).orth_ne n)
  exact ⟨θ,u,fun h => (euclid M).h_ne d (m _ h),d,t⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
