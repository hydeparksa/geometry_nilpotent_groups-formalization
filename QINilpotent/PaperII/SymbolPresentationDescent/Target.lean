module

public import QINilpotent.PaperII.SymbolPresentationDescent.Image

/-! A derived action on the target induces stability and detects invariant images. -/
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
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
open Stratified
variable {f g z : Free (Vec V)}
variable {x y : Vec V}

variable {W : Type*} [LieRing W] [LieAlgebra ℂ W]
    {φ : Vec V →ₗ[ℂ] W} {A : End ℂ W}


def Acts (H : Stratified e D i c) (φ : Vec V →ₗ[ℂ] W)
    (X : Vec (V →L[ℝ] V)) (A : End ℂ W) :=
  (∀ v w, A ⁅v,w⁆ = ⁅A v,w⁆ + ⁅v,A w⁆) ∧ ∀ x, A (φ x) = φ (dv H X x)

structure Target (H : Stratified e D i c) (φ : Vec V →ₗ[ℂ] W) : Prop where
  action : ∀ X ∈ semisimpleC (fullGroup H.horizontal), ∃ A, Acts H φ X A
  separates : ∀ w, (∀ X ∈ semisimpleC (fullGroup H.horizontal),
    ∀ A, Acts H φ X A → A w = 0) → w = 0

def Extends (_H : Stratified e D i c) (φ : Vec V →ₗ[ℂ] W) :=
  ∃ F : Vec L →ₗ[ℂ] W, F.comp (base i) = φ ∧ ∀ u v, F (bracketC e u v) = ⁅F u,F v⁆

theorem Acts.commute (a : Acts H φ X' A) (f : Free (Vec V)) :
    A (lift φ f) = lift φ (freeAction H X' f) := by
  induction f using free_induction with
  | gen u => rw [free_generator,lift_generator,lift_generator,a.2]
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add v w p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul t v p => rw [map_smul,map_smul,p,map_smul,map_smul]
  | bracket v w p q => rw [LieHom.map_lie,a.1,p,q,free_bracket,map_add,LieHom.map_lie,LieHom.map_lie]

theorem Target.stable (a : Target H φ) : Stable H (lift φ).ker := by
  intro X m u d
  obtain ⟨A,t⟩ := a.action X m
  rw [LieHom.mem_ker,← t.commute,LieHom.mem_ker.mp d,map_zero]

theorem Target.withoutFixed (a : Target H φ) : WithoutFixed H (lift φ).ker := by
  intro f t
  refine LieHom.mem_ker.mpr (a.separates _ (fun X m A b => ?_))
  rw [b.commute,LieHom.mem_ker.mp (t X m)]

omit [FiniteDimensional ℝ L] in
theorem extends_iff : Extends H φ ↔ ideal H ≤ (lift φ).ker := by
  constructor
  · rintro ⟨F,u,t⟩
    have d : lift φ = lift (F.comp (base i)) := by rw [u]
    have w : (lift φ).toLinearMap = F.comp (evaluate H) := by
      rw [d]
      apply LinearMap.ext
      intro f
      change lift (F.comp (base i)) f = F (evaluate H f)
      induction f using free_induction with
      | gen u => rw [eval_gen,lift_generator]; rfl
      | zero => rw [map_zero,map_zero,map_zero]
      | add v w p q => rw [map_add,p,q,map_add,map_add]
      | mul t v p => rw [map_smul,p,map_smul,map_smul]
      | bracket v w p q => rw [LieHom.map_lie,p,q,eval_lie,t]
    intro f m
    change (lift φ).toLinearMap f = 0
    rw [w,LinearMap.comp_apply,mem_ideal.mp m,map_zero]
  intro d
  obtain ⟨j,t⟩ := (evaluate H).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (eval_onto H))
  let F := (lift φ).toLinearMap.comp j
  have r (f : Free (Vec V)) : F (evaluate H f) = lift φ f := by
    have k : j (evaluate H f) - f ∈ ideal H := mem_ideal.mpr (by
      rw [map_sub,← LinearMap.comp_apply,t,LinearMap.id_apply,sub_self])
    exact sub_eq_zero.mp ((map_sub (lift φ) _ _).symm.trans (LieHom.mem_ker.mp (d k)))
  refine ⟨F,LinearMap.ext (fun u => ?_),?_⟩
  · rw [LinearMap.comp_apply,← eval_gen H u,r,lift_generator]
  intro u v
  obtain ⟨f,rfl⟩ := eval_onto H u
  obtain ⟨g,rfl⟩ := eval_onto H v
  rw [← eval_lie,r,r,r,LieHom.map_lie]

end SymbolComplex.Presentation

end QINilpotent.PaperII
