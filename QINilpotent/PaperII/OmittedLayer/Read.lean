module

public import QINilpotent.PaperII.OmittedLayer.Tower

/-! Read off the matrix in a chosen degree. Beyond the last stratum this linear map is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
namespace Tower
variable (R : Tower H P m)
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]

noncomputable def read (j : ℕ) : L →ₗ[ℝ] E :=
  if p : j ≤ m then
    let a (x : L) := (R.source (H.layer_mem j x)).choose
    have g (x : L) : (a x,H.layer j x) ∈ R.joint j := (R.source (H.layer_mem j x)).choose_spec
    { toFun := a
      map_add' := fun x y => R.injective p (g (x+y)) (by
        rw [map_add]
        exact (R.joint j).add_mem (g x) (g y))
      map_smul' := fun t x => R.injective p (g (t • x)) (by
        rw [map_smul]
        exact (R.joint j).smul_mem t (g x)) }
  else 0

theorem read_joint (j : ℕ) (u : L) : (R.read j u,H.layer j u) ∈ R.joint j := by
  rw [read]
  split
  · exact (R.source (H.layer_mem j u)).choose_spec
  next b =>
    have w := H.layer_mem j u
    rw [R.last.zero (lt_of_not_ge b),Submodule.mem_bot] at w
    rw [w,LinearMap.zero_apply]
    exact (R.joint j).zero_mem

theorem self (h : u ∈ stratum e i j) : (R.read j u,u) ∈ R.joint j := by
  have t := R.read_joint j u
  rwa [H.layer_eq h] at t

theorem read_mem (j : ℕ) (u : L) : R.read j u ∈ P.part ((j:ℤ)+1) := R.first (R.read_joint j u)

theorem read_eq (p : j ≤ m) (h : (a,u) ∈ R.joint j) : R.read j u = a :=
  R.injective p (R.self (R.second h)) h

theorem read_zero (q : j ≠ k) (h : u ∈ stratum e i j) : R.read k u = 0 := by
  by_cases p : k ≤ m
  · have g := R.read_joint k u
    rw [H.layer_zero q h] at g
    exact R.injective p g (R.joint k).zero_mem
  simp [read,p]

theorem read_lie (p : j+k+1 ≤ m) (h : u ∈ stratum e i j) (g : v ∈ stratum e i k) :
    R.read (j+k+1) (e.ad u v) = ⁅R.read j u,R.read k v⁆ :=
  R.read_eq p (R.bracket (R.self h) (R.self g))

include R

theorem vanish (p : m < j+k+1) (h : u ∈ stratum e i j) (g : v ∈ stratum e i k) :
    e.ad u v = 0 :=
  (Submodule.mem_bot ℝ).mp ((R.last.zero p) ▸ H.ad_mem h g : e.ad u v ∈ (⊥ : Submodule ℝ L))

theorem kill (h : u ∈ stratum e i m) (v : L) : e.ad v u = 0 := by
  induction v using H.layer_induction with
  | mem j v g => exact R.vanish (by omega) g h
  | zero => simp
  | add v w a b => rw [map_add,add_apply,a,b,add_zero]

end Tower

end QINilpotent.PaperII.RankOne
