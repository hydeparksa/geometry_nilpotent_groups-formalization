module

public import QINilpotent.PaperII.Pfaffian.Formula

/-! The boundary of a decomposable four-chain in the conventions of the paper. -/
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
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

noncomputable def four (a b c d : L) : Chain L 4 := simple ![a,b,c,d]

omit [FiniteDimensional ℝ L] in
theorem four_apply (a b c d : L) (f : Form L 4) : four a b c d f = f ![a,b,c,d] := rfl

omit [FiniteDimensional ℝ V] in
theorem four_boundary (H : Stratified e D i c) (a : Form L 3) (x₀ x₁ x₂ x₃ : L) :
    four x₀ x₁ x₂ x₃ (ce e a) =
      -a ![e.ad x₀ x₁,x₂,x₃]
      + a ![e.ad x₀ x₂,x₁,x₃]
      - a ![e.ad x₀ x₃,x₁,x₂]
      - a ![e.ad x₁ x₂,x₀,x₃]
      + a ![e.ad x₁ x₃,x₀,x₂]
      - a ![e.ad x₂ x₃,x₀,x₁] := by
  rw [four_apply]
  rw [ce_apply H,terms,Fin.sum_univ_three,
    show Finset.Ici (0 : Fin 3) = {0,1,2} by decide,
    show Finset.Ici (1 : Fin 3) = {1,2} by decide,
    show Finset.Ici (2 : Fin 3) = {2} by decide]
  simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton]
  rw [show (0 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth ![x₀,x₁,x₂,x₃]) =
      ![x₂,x₃] from by funext l; fin_cases l <;> rfl,
    show (1 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth ![x₀,x₁,x₂,x₃]) =
      ![x₁,x₃] from by funext l; fin_cases l <;> rfl,
    show (2 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth ![x₀,x₁,x₂,x₃]) =
      ![x₁,x₂] from by funext l; fin_cases l <;> rfl,
    show (1 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth ![x₀,x₁,x₂,x₃]) =
      ![x₀,x₃] from by funext l; fin_cases l <;> rfl,
    show (2 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth ![x₀,x₁,x₂,x₃]) =
      ![x₀,x₂] from by funext l; fin_cases l <;> rfl,
    show (2 : Fin 3).removeNth ((2 : Fin 3).castSucc.removeNth ![x₀,x₁,x₂,x₃]) =
      ![x₀,x₁] from by funext l; fin_cases l <;> rfl]
  change -(((-1:ℤ)^0 • a ![e.ad x₀ x₁,x₂,x₃] +
       ((-1:ℤ)^1 • a ![e.ad x₀ x₂,x₁,x₃] +
       (-1:ℤ)^2 • a ![e.ad x₀ x₃,x₁,x₂])) +
     ((-1:ℤ)^2 • a ![e.ad x₁ x₂,x₀,x₃] +
       (-1:ℤ)^3 • a ![e.ad x₁ x₃,x₀,x₂]) +
     ((-1:ℤ)^4 • a ![e.ad x₂ x₃,x₀,x₁])) = _
  norm_num
  ring

end QINilpotent.PaperII.RankOne
