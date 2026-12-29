module

public import QINilpotent.PaperII.SymbolComplexCap.Cut

/-! A class which restricts to zero factors through contraction on all two-cycles. The functional can be taken in the prescribed weight. -/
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

structure Divides (R : Cohomology H 1 q M) (P : Gauge H 1) (K : ChamberC H ι)
    (μ : ι → ℝ) (ρ : Dual ℂ (Vec V)) (θ : ι → ℝ) (l : Dual ℂ (Vec M))
    (ℓ : Dual ℂ (Vec (Chain L 1))) : Prop where
  onCycle : ∀ B, bd H 1 B = 0 → ℓ (con 1 (cov H ρ) B) = l (base (R.project P) B)
  off : ∀ ⦃j κ C⦄, PureC K μ j κ C → (j+1,κ) ≠ (q,q • μ - θ) → ℓ C = 0

theorem divides (P : Gauge H 1) (h : K.Highest μ ρ) (r : K.High R θ l)
    (t : ¬ Restricted R ρ l) : ∃ ℓ, Divides R P K μ ρ θ l ℓ := by
  let J := (con 1 (cov H ρ)).comp (sub e D 1 q)
  have f : J.ker ≤ (l.comp (base R.cls)).ker :=
    fun B m => of_not_not fun s => t ⟨B,m,s⟩
  obtain ⟨L,u⟩ := SymbolTest.factor f
  obtain ⟨z,k⟩ := DFunLike.ne_iff.mp r.ne
  obtain ⟨C,c⟩ := base_onto R.onto z
  have n : con 1 (cov H ρ) (sub e D 1 q C) ≠ 0 := by
    intro w
    exact t ⟨_,w,by rw [c]; exact k⟩
  obtain ⟨s,j,_⟩ := degree_con H ((cycle_iffC H).mp (sub_cycle C)).2 (coord_cov H ρ) n
  let δ := q • μ - θ
  refine ⟨L.comp (piece K μ 1 s δ),?_,?_⟩
  · intro B b
    have d : piece K μ 2 q δ B ∈ (cycles e D 1 q).baseChange ℂ :=
      (cycle_iffC H).mpr ⟨by rw [piece_bd,b,map_zero],(piece_pure _ _ _ _ _).deg⟩
    obtain ⟨D',e⟩ := sub_onto d
    rw [LinearMap.comp_apply,← piece_cap h,show s+1=q by omega,← e]
    have w := u D'
    change L (con 1 (cov H ρ) (sub _ _ _ _ D')) = l (base R.cls D') at w
    rw [w,← sub_project R P D',e]
    exact piece_row P r B
  intro i κ C a v
  have b : (i,κ) ≠ (s,δ) := by
    intro w
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
    exact v (Prod.ext (by omega) rfl)
  rw [LinearMap.comp_apply,piece_off a b,map_zero]

theorem projected_bd (R : Cohomology H n q M) (P : Gauge H n)
    (K : ChamberC H ι) (C : Vec (Chain L (n+2))) : base (R.project P) (bd H (n+1) C) = 0 := by
  induction C using pureC_induction K 0 with
  | zero => rw [map_zero,map_zero]
  | add x y a b => rw [map_add,map_add,a,b,add_zero]
  | mul t x a => rw [map_smul,map_smul,a,smul_zero]
  | base j κ C b =>
    by_cases v : j = q
    · subst j
      apply (projected_kernel R P ((cycle_iffC H).mpr ⟨bd_bd H _,b.boundary.deg⟩)).mpr
      exact mem_map (f := boundaryMap H (n+1))
        (fun _ x => boundaries_iff.mpr ⟨_,x,rfl⟩) b.deg
    suffices (R.project P).comp (cut H _ q) = R.project P by
      conv => lhs; rw [← this,base_comp,LinearMap.comp_apply,cut_offC H b.boundary.deg v,map_zero]
    apply LinearMap.ext
    intro u
    apply congrArg R.cls
    apply Subtype.ext
    exact congrArg P.P (cut_on H (cut_degree H q u))

end SymbolComplex

end QINilpotent.PaperII
