module

public import QINilpotent.PaperII.SymbolPresentationIdeal.Basic
public import QINilpotent.PaperII.SymbolPresentationFree.Cut

/-! The defining map respects the graded projections and has homogeneous preimages. -/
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
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}

omit [FiniteDimensional ℝ L]

theorem Monomial.layer_of_eval (H : Stratified e D i c) (a : Monomial (Vec V) n f) :
    ∃ j, n = j+1 ∧ evaluate H f ∈ layer e i j := by
  induction a with
  | single u => rw [eval_gen];exact ⟨0,rfl,layer_first _ _ _⟩
  | bracket _ _ t r =>
    obtain ⟨j,rfl,h⟩ := t
    obtain ⟨k,rfl,b⟩ := r
    rw [eval_lie]
    exact ⟨j+k+1,by omega,mem_map₂ (b := bracketR e) (fun _ _ h t => H.ad_mem h t) h b⟩

theorem eval_layer (H : Stratified e D i c) (v : f ∈ part (Vec V) (q+1)) :
    evaluate H f ∈ layer e i q := by
  induction v using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j,e,h⟩ := Monomial.layer_of_eval H m
    rwa [Nat.succ.inj e]
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ p q => rw [map_add];exact Submodule.add_mem _ p q
  | smul _ _ _ p => rw [map_smul];exact Submodule.smul_mem _ _ p

omit [FiniteDimensional ℝ V] in
theorem project_layer (H : Stratified e D i c) (v : x' ∈ layer e i k) :
    base (H.layer k) x' = x' :=
  base_fix.mpr ⟨H.layer_eq (mem_base.mp v).1,H.layer_eq (mem_base.mp v).2⟩

omit [FiniteDimensional ℝ V] in
theorem project_other (H : Stratified e D i c) (v : x' ∈ layer e i k) (t : k ≠ q) :
    base (H.layer q) x' = 0 :=
  base_ker.mpr ⟨H.layer_zero t (mem_base.mp v).1,H.layer_zero t (mem_base.mp v).2⟩

theorem eval_proj (H : Stratified e D i c) (q : ℕ) (f : Free (Vec V)) :
    evaluate H (proj _ (q+1) f) = base (H.layer q) (evaluate H f) := by
  have t : f ∈ ⨆ j, part (Vec V) j := (spans _).ge Submodule.mem_top
  induction t using Submodule.iSup_induction' _ with
  | zero => rw [map_zero,map_zero,map_zero]
  | add _ _ _ _ p r => rw [map_add,map_add,p,r,map_add,map_add]
  | mem j f h =>
    cases j with
    | zero =>
      rw [part_zero,Submodule.mem_bot] at h
      rw [h,map_zero,map_zero,map_zero]
    | succ k =>
      by_cases z : k = q
      · subst k
        rw [proj_on h,project_layer H (eval_layer H h)]
      rw [proj_off h (Nat.succ_ne_succ_iff.mpr z),map_zero,project_other H (eval_layer H h) z]

theorem layer_lift (H : Stratified e D i c) (h : x' ∈ layer e i q) :
    ∃ f ∈ part (Vec V) (q+1), evaluate H f = x' := by
  obtain ⟨f,rfl⟩ := eval_onto H x'
  exact ⟨_,proj_mem _ f,(eval_proj H _ f).trans (project_layer H h)⟩

theorem proj_source (v : f ∈ ideal H) (q : ℕ) : proj _ q f ∈ source H q := by
  refine ⟨?_,proj_mem _ _⟩
  change evaluate H (proj _ q f) = 0
  cases q with
  | zero =>
    have t := proj_mem 0 f
    rw [part_zero,Submodule.mem_bot] at t
    rw [t,map_zero]
  | succ q => rw [eval_proj,mem_ideal.mp v,map_zero]

end SymbolComplex.Presentation

end QINilpotent.PaperII
