module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Coroot

/-! First relations with the Cartan on forms transported by negative transpose. -/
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
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T}
    {β γ τ : Axes (fullGroup H.horizontal) T U → ℝ}

namespace Inverse

theorem Highest.vector (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (h : Highest (K.transport p) μ ρ) : ∃ ξ, K.Highest μ ξ := by
  obtain ⟨u,rfl⟩ := (euclid V).flat.surjective ρ
  have n := (map_ne_zero_iff _ (euclid V).flat.injective).mp h.ne
  have b := (horizontal_eig p).mp h.wt
  refine ⟨(euclid V).h u,fun z => (euclid V).h_ne n (by rw [z,LinearMap.zero_apply]),?_,?_⟩
  · intro j x
    have y := dv_adj H (K.axis j) u x
    rw [her,show dv H (K.axis j) u = _ from b j,RealPair.h_smul,
      Complex.conj_ofReal,LinearMap.smul_apply,smul_eq_mul] at y
    exact y.symm
  rintro X ⟨m,r,s,e⟩ y
  refine ChamberC.directional her m e (((euclid V).h u).comp ((dv H).flip y)).ker ?_
  intro γ Y t a
  change (euclid V).h u (dv H Y y) = 0
  have d : (K.transport p).Positive (negTranspose V (starOp Y)) := by
    rw [ChamberC.transport_positive,negTranspose_negTranspose]
    exact (t.star p her).positive (by rw [Pi.neg_apply,a];exact neg_pos.mpr s)
  have k := h.top _ d
  rw [horizontal_flat,map_eq_zero_iff _ (euclid V).flat.injective] at k
  have z := dv_adj H (starOp Y) u y
  rwa [k,starOp_starOp,RealPair.h_zero,LinearMap.zero_apply,eq_comm] at z

noncomputable abbrev forms (d : Aligned H Y₀ U) := d.K.transport d.chamber.polar

section
variable [IsIsometricSMul G G] (d : Aligned H Y₀ U) (x₀ : Absolute H)
    (bad : ¬ globalAffinity D) (h : Highest (forms d) τ ρ)
include x₀ bad h

theorem short_relation (t : HighWeight (forms d) q γ)
    (v : NoHigher (forms d) τ 1 q (q • τ - γ)) :
    (forms d).Simple (q • τ - γ) ∧ Mark (forms d) τ (q • τ - γ) := by
  obtain ⟨ξ,b⟩ := h.vector d.chamber.polar d.hermitian
  rw [forms,ChamberC.transport_simple,mark_iff]
  exact Presentation.first_relations d x₀ bad b ((relations_highest d.chamber.polar).mp t)
    ((relations_noHigher d.chamber.polar).mp v)

theorem consequence (t : HighWeight (forms d) q γ) (a : ¬ (forms d).Simple (q • τ - γ)) :
    ∃ j β, q < j ∧ (q • τ - γ) - (j • τ - β) ∈ (forms d).cone ∧ q • τ - γ ≠ j • τ - β ∧
      HighWeight (forms d) j β ∧ (forms d).Simple (j • τ - β) ∧
      Mark (forms d) τ (j • τ - β) := by
  obtain ⟨ξ,b⟩ := h.vector d.chamber.polar d.hermitian
  simp only [forms,ChamberC.transport_simple,mark_iff,ChamberC.transport_cone,
    relations_highest] at t a ⊢
  exact Presentation.consequence d x₀ bad b t a

end

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
