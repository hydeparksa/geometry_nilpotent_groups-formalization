module

public import QINilpotent.PaperII.OmittedLayer.Closed

/-! Equivariance of the omitted bracket for maps and for infinitesimal actions. -/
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
variable {F : Module.End ℝ E} {Q : Module.End ℝ L}

def Matched (F : Module.End ℝ E) (Q : Module.End ℝ L) :=
  ∀ ⦃j a u⦄, (a,u) ∈ R.joint j → (F a,Q u) ∈ R.joint j

theorem at_pair (g : (a,u) ∈ R.joint j) (h : (b,v) ∈ R.joint k) :
    R.omitted u v = if j+k = m then ⁅a,b⁆ else 0 := by
  split
  · exact R.value ‹_› g h
  exact R.off ‹_› (R.second g) (R.second h)

theorem natural (t : R.Matched F Q) (w : ∀ a b, F ⁅a,b⁆ = ⁅F a,F b⁆) (u v : L) :
    R.omitted (Q u) (Q v) = F (R.omitted u v) := by
  induction u using H.layer_induction with
  | zero => simp
  | add x y a b => rw [map_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,a,b]
  | mem j u h =>
    induction v using H.layer_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
    | mem k v g =>
      rw [R.at_pair (t (R.self h)) (t (R.self g)),R.at_pair (R.self h) (R.self g)]
      split <;> simp [w]

theorem derive (t : R.Matched F Q) (w : ∀ a b, F ⁅a,b⁆ = ⁅F a,b⁆ + ⁅a,F b⁆) (u v : L) :
    R.omitted (Q u) v + R.omitted u (Q v) = F (R.omitted u v) := by
  induction u using H.layer_induction with
  | zero => simp
  | add x y a b =>
    simp only [map_add,LinearMap.add_apply,← a,← b]
    abel
  | mem j u h =>
    induction v using H.layer_induction with
    | zero => simp
    | add x y a b =>
      simp only [map_add,← a,← b]
      abel
    | mem k v g =>
      rw [R.at_pair (t (R.self h)) (R.self g),R.at_pair (R.self h) (t (R.self g)),
        R.at_pair (R.self h) (R.self g)]
      split <;> simp [w]

theorem scales {s : ℝ} (p : 0 < s) (u v : L) :
    R.omitted (D.linear e s u) (D.linear e s v) = s^(m+2) • R.omitted u v := by
  induction u using H.layer_induction with
  | zero => simp
  | add x y a b => simp only [map_add,LinearMap.add_apply,a,b,smul_add]
  | mem j u h =>
    induction v using H.layer_induction with
    | zero => simp
    | add x y a b => simp only [map_add,a,b,smul_add]
    | mem k v g =>
      rw [H.weight h p,H.weight g p,map_smul R.omitted,LinearMap.smul_apply,map_smul,smul_smul,← pow_add]
      by_cases a : j+k = m
      · rw [show j+1+(k+1) = m+2 by omega]
      rw [R.off a h g,smul_zero,smul_zero]

end Tower

end QINilpotent.PaperII.RankOne
