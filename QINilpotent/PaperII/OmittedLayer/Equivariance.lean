module

public import QINilpotent.PaperII.OmittedLayer.Natural

/-! Match the matrix actions on the highest-vector frame and carry them to all layers. -/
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
namespace Tower
variable {R : Tower H P m}
    {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}

def On (R : Tower H P m) (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (g : μ (coroot α) = r) :=
  R.input = f.input d h g

theorem exists_on (last : Last H m) (c :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Comparison (f.input d h g)) : ∃ R : Tower H P m, R.On f d h g :=
  ⟨⟨last,_,f.input_range d h g,c⟩,rfl⟩

namespace On
variable (l : R.On f d h g)
include l

theorem generator (y : V) : ((f.equiv d h g y).val,i y) ∈ R.joint 0 := by
  have b : R.input (f.equiv d h g y) = i y := by
    rw [show R.input = _ from l]
    exact f.input_eq d h g _ y rfl
  exact ⟨_,Prod.ext rfl b⟩

theorem source (z : P.P) : ∃ y : V, z = f.equiv d h g y ∧ R.input z = i y := by
  obtain ⟨y,rfl⟩ := (f.equiv d h g).surjective z
  exact ⟨y,rfl,by rw [show R.input = _ from l]; exact f.input_eq d h g _ y rfl⟩

theorem infinitesimal (M : Model H W) (p : X ∈ alg (fullGroup H.horizontal)) (k : a ∈ P.k)
    (t : ∀ y, (f.equiv d h g (X y)).val = ⁅a,(f.equiv d h g y).val⁆) :
    R.Matched (LieAlgebra.ad ℝ E a) (M.infinitesimal X) := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    obtain ⟨B,r,q⟩ := derivation M p
    have z (x : P.P) : R.input ⟨⁅a,x.val⁆,P.kp k x.property⟩ = B (R.input x) := by
      obtain ⟨y,rfl,u⟩ := l.source x
      rw [u,r,show R.input = _ from l]
      exact f.input_eq d h g _ _ (t y)
    intro j b u m
    rw [← q]
    exact RealLayers.propagate k B z m

theorem symmetry (p : Based (fullGroup H.horizontal) Y μ α X) (F : E →ₗ⁅ℝ⁆ E)
    (a : F f.p = f.p) (b : ∀ u, F (f.F u) = f.F (d.change X u)) :
    R.Matched F.toLinearMap (extend H X).toLinearMap := by
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    obtain ⟨A,t,e₁⟩ := p.full
    let B : L →ₗ⁅ℝ⁆ L := { (extend H X).toLinearMap with
      map_lie' := fun {u v} => by rw [← e₁]; exact Homology.bracket (extend_realises H t) u v }
    have z (x : P.P) : ((1:ℝ) • F x.val,B (R.input x)) ∈ RealLayers.joint R.input 0 := by
      obtain ⟨y,rfl,u⟩ := l.source x
      have step : (f.equiv d h g (X y)).val = F (f.equiv d h g y).val :=
        f.transport d h g p F.toLinearMap a
          (fun v w => by change F ⁅_,_⁆ = _; rw [F.map_lie,b]; rfl) y
      rw [one_smul,u,← step]
      change (_,extend H X (i y)) ∈ _
      rw [show extend H X (i y) = i (X y) from (extend_lift H (subset_closure p.full)).first _]
      exact l.generator _
    intro j a u m
    have t := RealLayers.scale_joint F B 1 z (p := (a,u)) (n := j) m
    rw [one_pow,one_smul] at t
    exact t

end On
end Tower

end QINilpotent.PaperII.RankOne
