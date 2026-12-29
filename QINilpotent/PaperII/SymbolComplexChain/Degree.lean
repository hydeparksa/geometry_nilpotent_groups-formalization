module

public import QINilpotent.PaperII.SymbolComplexChain.Twist

/-! The Carnot grading and the complexification of real homogeneous cycles. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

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

def realDegree (e : ExpChart G L) (D : Dilations G) (n j : ℕ) : Submodule ℝ (Chain L n) where
  carrier := {C | chainWeight e D j C}
  zero_mem' := fun _ _ _ => (smul_zero _).symm
  add_mem' := fun a b r hr β =>
    (congrArg₂ (· + ·) (a r hr β) (b r hr β)).trans (smul_add _ _ _).symm
  smul_mem' := fun t _ a r hr β =>
    (congrArg (t • ·) (a r hr β)).trans (smul_comm _ _ _)

noncomputable abbrev degree (e : ExpChart G L) (D : Dilations G) (n j : ℕ) :=
  (realDegree e D n j).baseChange ℂ

noncomputable abbrev layer (e : ExpChart G L) (i : V →ₗ[ℝ] L) (k : ℕ) :=
  (stratum e i k).baseChange ℂ

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem degree_iff : C' ∈ degree e D n j ↔ chainWeight e D j (re C') ∧ chainWeight e D j (im C') :=
  mem_base (P := realDegree e D n j)

omit [FiniteDimensional ℝ V]

theorem cycle_iffC (H : Stratified e D i c) :
    B' ∈ (cycles e D n j).baseChange ℂ ↔ bd H n B' = 0 ∧ B' ∈ degree e D (n+1) j := by
  rw [mem_base,bd,base_ker,degree_iff,← cycle_iff H,← cycle_iff H]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem degree_limit (H : Stratified e D i c) (h : C' ∈ degree e D n j)
    (u : C' ≠ 0) : j ≤ n*(c+1) := by
  by_contra v
  apply u
  apply coordinates
  · rw [map_zero]
    exact of_not_not fun z => v (degree_bound H (degree_iff.mp h).1 z)
  · rw [map_zero]
    exact of_not_not fun z => v (degree_bound H (degree_iff.mp h).2 z)

theorem degree_cut (H : Stratified e D i c) :
    C' ∈ degree e D n j ↔ base (cut H n j) C' = C' := by
  rw [degree_iff,base_fix]
  have s (Z : Chain L n) (h : cut H n j Z = Z) : chainWeight e D j Z := by
    have d := cut_degree (H := H) j Z
    rwa [h] at d
  exact ⟨fun t => ⟨cut_on H t.1,cut_on H t.2⟩,fun t => ⟨s _ t.1,s _ t.2⟩⟩

theorem degree_bd (H : Stratified e D i c) (h : B' ∈ degree e D (n+1) j) :
    bd H n B' ∈ degree e D n j := mem_map (fun _ m => boundary_weight H m) h

theorem degree_ins (H : Stratified e D i c) (a : x' ∈ layer e i k) (b : C' ∈ degree e D n j) :
    ins n x' C' ∈ degree e D (n+1) (k+1+j) :=
  mem_map₂ (b := insR n) (fun _ _ h t => inserted_weight H h t) a b

omit [FiniteDimensional ℝ L] in
theorem layer_first (e : ExpChart G L) (i : V →ₗ[ℝ] L) (u : Vec V) :
    base i u ∈ layer e i 0 := by
  rw [layer,mem_base,re_base,im_base]
  exact ⟨mem_first_stratum _ _ _,mem_first_stratum _ _ _⟩

omit [FiniteDimensional ℝ L] in
theorem layer_vertical (H : Stratified e D i c) (t : k ≠ 0) (a : x' ∈ layer e i k) :
    base H.first x' = 0 :=
  base_ker.mpr ⟨Frame.vertical H t (mem_base.mp a).1,Frame.vertical H t (mem_base.mp a).2⟩

end SymbolComplex

end QINilpotent.PaperII
