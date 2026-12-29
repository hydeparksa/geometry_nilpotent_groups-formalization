module

public import QINilpotent.PaperII.SymbolCohomologyCriterion.Relation
public import QINilpotent.PaperII.SymbolPresentationSplit.Hopf

/-! Identification of homogeneous second cohomology with the dual of the relations. -/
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

section
variable (K₀ : ChamberC H ι) (R₀ : Cohomology H 1 q M) (P₀ : Gauge H 1)

noncomputable def dualHopf : Classes H 0 1 q ≃ₗ[ℂ] Dual ℂ (Presentation.Relations H q) :=
  (realise R₀ P₀).symm.trans (Presentation.hopf K₀ R₀ P₀).dualMap

theorem dualHopf_realise (l : Dual ℂ (Vec M)) (z : Presentation.Relations H q) :
    dualHopf K₀ R₀ P₀ (realise R₀ P₀ l) z = l (Presentation.hopf K₀ R₀ P₀ z) := by
  rw [dualHopf,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.dualMap_apply]

theorem dualHopf_action (m : X ∈ algebraC (fullGroup H.horizontal))
    (v : Classes H 0 1 q) (z : Presentation.Relations H q) :
    dualHopf K₀ R₀ P₀ (act m 1 q v) z =
      dualHopf K₀ R₀ P₀ v (Presentation.relAction H q m z) := by
  obtain ⟨l,rfl⟩ := (realise R₀ P₀).surjective v
  rw [act_realise,dualHopf_realise,dualHopf_realise,Presentation.hopf_action]
  rfl

theorem dualHopf_group (m : A ∈ operators (fullGroup H.horizontal))
    (v : Classes H 0 1 q) (z : Presentation.Relations H q) :
    dualHopf K₀ R₀ P₀ (pullback m 1 q v) z =
      dualHopf K₀ R₀ P₀ v (Presentation.change m q z) := by
  obtain ⟨l,rfl⟩ := (realise R₀ P₀).surjective v
  rw [pullback_realise,dualHopf_realise,dualHopf_realise,Presentation.hopf_group]
  rfl

end

theorem relation_weight (p : PolarGroup (fullGroup H.horizontal)) :
    HasWeight K 1 q θ ↔ Presentation.HasWeight K q θ := by
  have t := (weight_iff (K := K) (μ := 0) (n := 1) (q := q) (δ := -θ) p).trans
    (Presentation.weight_iff_class p).symm
  simpa only [label,smul_zero,zero_sub,neg_neg] using t

theorem relation_highest (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian) :
    HighWeight K q θ ↔ Presentation.Highest K q θ :=
  (high_iff p her).trans (Presentation.highest_iff p).symm

theorem relation_noHigher (p : PolarGroup (fullGroup H.horizontal)) :
    NoHigher K μ 1 q δ ↔ Presentation.NoHigher K μ q δ :=
  (noHigher_iff p).trans (Presentation.noHigher_iff p).symm

end SymbolComplex.Cohom

end QINilpotent.PaperII
