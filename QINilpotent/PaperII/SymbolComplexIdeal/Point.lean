module

public import QINilpotent.PaperII.SymbolComplexCap.Lower

/-! The first two exterior powers and the bracket over the complex numbers. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H 1} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}
variable {ℓ : Dual ℂ (Vec (Chain L 1))}

noncomputable abbrev point : Vec L →ₗ[ℂ] Vec (Chain L 1) := base SymbolLoss.point
noncomputable abbrev pair : Vec L →ₗ[ℂ] Vec L →ₗ[ℂ] Vec (Chain L 2) := base₂ SymbolLoss.pair

theorem point_eq (x : Vec L) : point x = ins 0 x (inc (simple ![])) := by
  induction x using vec_induction with
  | real v => rw [ins_inc,base_inc]; rfl
  | add v w p q => rw [map_add,p,q,map_add,LinearMap.add_apply]
  | mul t v p => rw [map_smul,p,map_smul,LinearMap.smul_apply]

theorem point_con (α : Dual ℂ (Vec L)) (x : Vec L) :
    con 0 α (point x) = α x • inc (simple ![]) := by rw [point_eq,con_zero]

theorem point_pure (a : LetterC K μ j δ x') : PureC K μ (j+1) δ (point x') := by
  rw [point_eq]
  have z := (pureC_zero K μ ![]).ins a
  rwa [add_zero,add_zero] at z

theorem point_action (H : Stratified e D i c) (a : X' ∈ algebraC (fullGroup H.horizontal))
    (x : Vec L) : point (dl H X' x) = dc H 1 X' (point x) := by
  refine (diffL H).natural (diffC H 1) (closed_full H) SymbolLoss.point ?_ a x
  exact fun _ _ _ => (SymbolLoss.point_push _ _).symm

theorem pair_ins (x y : Vec L) : pair x y = ins 1 x (point y) := by
  induction x using vec_induction with
  | add x z h k => rw [map_add,LinearMap.add_apply,h,k,map_add,LinearMap.add_apply]
  | mul t x h => rw [map_smul,LinearMap.smul_apply,h,map_smul,LinearMap.smul_apply]
  | real v =>
    rw [pair,base₂_inc,ins_inc]
    exact LinearMap.congr_fun (base_ext (f := base (SymbolLoss.pair v))
      (g := (base (insertAt 1 v)).comp point) (fun _ => rfl)) y

theorem pair_con (α : Dual ℂ (Vec L)) (x y : Vec L) :
    con 1 α (pair x y) = α x • point y - α y • point x := by
  rw [pair_ins,eq_sub_of_add_eq (con_ins α x _),point_con,map_smul,← point_eq]

omit [FiniteDimensional ℝ V] in
theorem pair_bd (H : Stratified e D i c) (x y : Vec L) :
    bd H 1 (pair x y) = -point (bracketC e x y) := by
  induction x using vec_induction with
  | add v w p q =>
    rw [map_add,LinearMap.add_apply,map_add,p,q,map_add,LinearMap.add_apply,map_add,neg_add]
  | mul t v p =>
    rw [map_smul,LinearMap.smul_apply,map_smul,p,map_smul,LinearMap.smul_apply,map_smul,smul_neg]
  | real v =>
    induction y using vec_induction with
    | add z x p q => rw [map_add,map_add,p,q,map_add,map_add,neg_add]
    | mul t x p => rw [map_smul,map_smul,p,map_smul,map_smul,smul_neg]
    | real w =>
      rw [pair,base₂_inc,base_inc,bd,base_inc,SymbolLoss.pair_boundary,map_smul,neg_one_smul,
        bracketC,base₂_inc,base_inc]
      rfl

theorem pair_top {S : Submodule ℂ (Vec (Chain L 2))} (t : ∀ x y, pair x y ∈ S) : S = ⊤ := by
  apply chains_top
  intro v
  have e : v = ![v 0,v 1] := by ext j; fin_cases j <;> rfl
  have p := t (inc (v 0)) (inc (v 1))
  rw [pair,base₂_inc,base_inc,SymbolLoss.pair_eq,← e] at p
  exact p

end SymbolComplex

end QINilpotent.PaperII
