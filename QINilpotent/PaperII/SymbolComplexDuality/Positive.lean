module

public import QINilpotent.PaperII.SymbolComplexDuality.Transport

/-! A directional eigenspace is spanned by the roots with that value on the regular element. -/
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
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

namespace ChamberC

theorem directional_span {r : ℝ} (p : X' ∈ semisimpleC (fullGroup H.horizontal))
    (v : K.adj K.dir X' = (r : ℂ) • X') (S : Submodule ℂ (Vec (V →L[ℝ] V)))
    (m : ∀ γ Y, K.At γ Y → γ K.dir = r → Y ∈ S) : X' ∈ S := by
  let A : End ℂ (Vec (V →L[ℝ] V)) := K.adj K.dir
  let U := A.eigenspace (r : ℂ)
  let W := ⨆ j : ℂ, ⨆ (_ : j ≠ (r : ℂ)), A.eigenspace j
  have t : semisimpleC (fullGroup H.horizontal) ≤ (S ⊓ U) ⊔ W := by
    apply K.root_span
    intro Y h γ b
    have e : Y ∈ A.eigenspace (γ K.dir : ℂ) := End.mem_eigenspace_iff.mpr (b K.dir)
    by_cases u : γ K.dir = r
    · exact Submodule.mem_sup_left ⟨m γ Y ⟨h,b⟩ u,by rw [u] at e; exact e⟩
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (γ K.dir : ℂ)
      (Submodule.mem_iSup_of_mem (fun d => u (Complex.ofReal_injective d)) e))
  obtain ⟨Y,⟨b,h⟩,Z,z,l⟩ := Submodule.mem_sup.mp (t p)
  have c : Z ∈ U := by
    rw [← add_sub_cancel_left Y Z,l]
    exact U.sub_mem (End.mem_eigenspace_iff.mpr v) h
  have d : Disjoint U W := iSupIndep_def.mp A.eigenspaces_iSupIndep _
  rw [Submodule.disjoint_def.mp d Z c z,add_zero] at l
  exact l ▸ b

theorem positive_span (p : K.Positive X') (S : Submodule ℂ (Vec (V →L[ℝ] V)))
    (m : ∀ γ Y, K.At γ Y → 0 < γ K.dir → Y ∈ S) : X' ∈ S := by
  obtain ⟨u,r,a,t⟩ := p
  exact directional_span (K := K) u t S (fun γ Y h v => m γ Y h (v.symm ▸ a))

theorem transport_positive (p : PolarGroup (fullGroup H.horizontal)) :
    (K.transport p).Positive X' ↔ K.Positive (negTranspose V X') := by
  constructor
  · rintro ⟨m,r,a,b⟩
    refine ⟨negTranspose_mem (closed_full H) p m,r,a,?_⟩
    have u := congrArg (negTranspose V) b
    rwa [transport_axis,transport_dir,negTranspose_comm,negTranspose_negTranspose,map_smul] at u
  rintro ⟨m,r,a,b⟩
  have v := negTranspose_mem (closed_full H) p m
  rw [negTranspose_negTranspose] at v
  refine ⟨v,r,a,negTranspose_injective ?_⟩
  rw [transport_axis,transport_dir,negTranspose_comm,negTranspose_negTranspose,map_smul,b]

theorem Highest.annihilation (h : K.Highest μ ρ) (a : Absolute H) (t : Eig K.hor μ u')
    (v : K.Positive X') : dv H X' u' = 0 := by
  apply positive_span v ((dv H).flip u').ker
  intro γ Y m b
  change dv H Y u' = 0
  by_contra n
  exact (not_le_of_gt (show μ K.dir < (μ+γ) K.dir from lt_add_of_pos_right _ b))
    (h.maximal a _ ⟨_,n,m.shift t⟩)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
