module

public import QINilpotent.PaperII.Pfaffian.Difference

/-! A uniform test for the vector string, including step three and one transverse dimension. -/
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
variable {z₀ z₁ : E}

theorem given_ends {x y w z r₁ t₁ : L} (g : (a,x) ∈ R.joint 0) (h : (b,y) ∈ R.joint 0)
    (r : (z₀,w) ∈ R.joint (m-1)) (l : (z₁,z) ∈ R.joint m)
    (u : (⁅a,b⁆,r₁) ∈ R.joint 1) (v : (⁅a,z₀⁆,t₁) ∈ R.joint m)
    (er : e.ad x y = r₁) (et : e.ad x w = t₁)
    (p : ⁅a,⁅a,b⁆⁆ = 0) (k : ⁅a,⁅a,z₀⁆⁆ = 0) (j : ⁅b,z₀⁆ = 0)
    (q : Q ⁅a,z₁⁆ ⁅⁅a,b⁆,z₀⁆ ≠ 0) : R.Detected Q sym := by
  have two := R.last.third
  have t := R.bracket g u
  rw [p] at t
  have xr : e.ad x r₁ = 0 := R.unique t (R.joint _).zero_mem
  have rw₀ := R.vanish (j := 1) (k := m-1) (by omega) (R.second u) (R.second r)
  have deg₁ := four_grade H (R.second g) (R.second h) (R.second v) (R.second l)
  have deg₂ := four_grade H (R.second g) (R.second u) (R.second r) (R.second l)
  rw [show 0+0+m+m+4 = 2*(m+2) by omega] at deg₁
  rw [show 0+1+(m-1)+m+4 = 2*(m+2) by omega] at deg₂
  have cyc := vector_cycle H x y r₁ w t₁ z er et xr rw₀
    (R.kill (R.second v)) (R.kill (R.second l))
  have det := R.difference Q sym g h u r v l k j q
  exact ⟨_,(grade e D (2*(m+2)) 4).sub_mem (x := four x y t₁ z)
    (y := four x r₁ w z) deg₁ deg₂,cyc,det⟩

omit [FiniteDimensional ℝ L] in
theorem left_step (g : (a,u) ∈ R.joint 0) (h : (b,v) ∈ R.joint j) (q : 0+j+1 = k) :
    (⁅a,b⁆,e.ad u v) ∈ R.joint k := by
  subst k
  exact R.bracket g h

theorem vector_ends {x y w z : L} (g : (a,x) ∈ R.joint 0) (h : (b,y) ∈ R.joint 0)
    (r : (z₀,w) ∈ R.joint (m-1)) (l : (z₁,z) ∈ R.joint m)
    (p : ⁅a,⁅a,b⁆⁆ = 0) (k : ⁅a,⁅a,z₀⁆⁆ = 0) (j : ⁅b,z₀⁆ = 0)
    (q : Q ⁅a,z₁⁆ ⁅⁅a,b⁆,z₀⁆ ≠ 0) : R.Detected Q sym := by
  have two := R.last.third
  exact R.given_ends Q sym (a := a) (b := b) (z₀ := z₀) (z₁ := z₁)
    (x := x) (y := y) (z := z) (w := w) (r₁ := e.ad x y) (t₁ := e.ad x w) g h r l
    (R.left_step g h (k := 1) rfl) (R.left_step g r (k := m) (by omega)) rfl rfl p k j q

theorem vector_witness (ha : a ∈ P.P) (hb : b ∈ P.P)
    (hw : z₀ ∈ P.part (m:ℤ)) (hz : z₁ ∈ P.part ((m:ℤ)+1))
    (p : ⁅a,⁅a,b⁆⁆ = 0) (k : ⁅a,⁅a,z₀⁆⁆ = 0) (j : ⁅b,z₀⁆ = 0)
    (q : Q ⁅a,z₁⁆ ⁅⁅a,b⁆,z₀⁆ ≠ 0) : R.Detected Q sym := by
  have two := R.last.third
  obtain ⟨x,g⟩ := R.lift (j := 0) (by omega) (a := a) (by simpa using ha)
  obtain ⟨y,h⟩ := R.lift (j := 0) (by omega) (a := b) (by simpa using hb)
  obtain ⟨z,l⟩ := R.lift le_rfl hz
  obtain ⟨w,r⟩ := R.lift (j := m-1) (by omega) (a := z₀)
    (by rwa [show (↑(m-1):ℤ)+1 = m by omega])
  exact R.vector_ends Q sym g h r l p k j q

end Tower

end QINilpotent.PaperII.RankOne
