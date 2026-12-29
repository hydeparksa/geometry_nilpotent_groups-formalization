module

public import QINilpotent.PaperII.Pfaffian.Formula

/-! The paired bracket defines an actual continuous alternating four-form. -/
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
namespace Tower
variable (R : Tower H P m)
    (Q : LinearMap.BilinForm ℝ E) (sym : ∀ a b, Q a b = Q b a)
omit [FiniteDimensional ℝ V]

theorem continuous_multi (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => L) ℝ) : Continuous F := by
  let b := Module.finBasis ℝ L
  have t (v : Fin n → L) : F v =
      ∑ r : Fin n → Fin (finrank ℝ L), (∏ i, b.coord (r i) (v i)) • F (b ∘ r) := by
    have h := F.map_sum (α := fun _ => Fin (finrank ℝ L))
      (fun i j => b.repr (v i) j • b j)
    simp only [b.sum_repr] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro r _
    exact F.map_smul_univ (fun i => b.coord (r i) (v i)) (b ∘ r)
  rw [funext t]
  apply continuous_finsetSum
  intro r _
  have c : Continuous (fun v : Fin n → L => ∏ i, b.coord (r i) (v i)) := by
    apply continuous_finsetProd
    exact fun i _ => (b.coord (r i)).continuous_of_finiteDimensional.comp (continuous_apply i)
  exact c.smul continuous_const

omit [FiniteDimensional ℝ L] in
include sym in
theorem repeated (x : Fin 4 → L) (i j : Fin 4) (e : x i = x j) (ne : i ≠ j) :
    R.pf Q (x 0) (x 1) (x 2) (x 3) = 0 := by
  have a (x y z : L) : R.pf Q x y x z = 0 := by rw [R.swap₂,R.zero₁ Q sym,neg_zero]
  have b (x y z : L) : R.pf Q x y z y = 0 := by rw [R.swap₃,R.zero₂,neg_zero]
  have c (x y z : L) : R.pf Q x y z x = 0 := by rw [R.swap₃,a,neg_zero]
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases cases i with rfl|rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl|rfl
  all_goals first | exact (ne rfl).elim | rw [e]
  all_goals simp only [R.zero₁ Q sym,R.zero₂,R.zero₃,a,b,c]

noncomputable def tensor : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => L) ℝ where
  toFun x := R.pf Q (x 0) (x 1) (x 2) (x 3)
  map_update_add' := by
    intro d p i x y
    obtain rfl : d = instDecidableEqFin 4 := Subsingleton.elim _ _
    have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases i with rfl|rfl|rfl|rfl <;> norm_num [pf,Function.update_apply,map_add] <;> ring
  map_update_smul' := by
    intro d p i t x
    obtain rfl : d = instDecidableEqFin 4 := Subsingleton.elim _ _
    have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases i with rfl|rfl|rfl|rfl <;> norm_num [pf,Function.update_apply,map_smul] <;> ring

noncomputable def square : Form L 4 :=
  ⟨⟨R.tensor Q,continuous_multi _⟩,R.repeated Q sym⟩

theorem square_apply (x : Fin 4 → L) :
    R.square Q sym x = R.pf Q (x 0) (x 1) (x 2) (x 3) := rfl

end Tower

end QINilpotent.PaperII.RankOne
