module

public import QINilpotent.PaperII.Chart.Orbit

/-! Group the weights by their losses outside a face.
The highest-space chart keeps all losses. A general face uses the
quotient by the span of its simple roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}

def level (μ : T →ₗ[ℝ] ℝ) (π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W) (j : W) :=
  {ν ∈ hWeights T | π (μ-ν) = j}

structure System (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V))
    (W : Type*) [AddCommGroup W] [Module ℝ W] : Type _ where
  torus : Torus G T
  closed : ClosedGroup G
  polar : PolarGroup G
  highest : T →ₗ[ℝ] ℝ
  direction : T
  label : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W
  height : W →ₗ[ℝ] ℝ
  eval : ∀ ξ, height (label ξ) = ξ direction
  exposed : Exposes direction (highest direction) (level highest label 0)

noncomputable def System.row (d : System G T W) (j : W) :=
  faceSpace (level d.highest d.label j)

noncomputable def System.indices (d : System G T W) : Finset W := by
  classical
  exact ((d.torus.finite_horizontal.image (fun ν => d.label (d.highest-ν))).toFinset).erase 0

variable {d : System G T W}

theorem System.index (d : System G T W) : j ∈ d.indices ↔
    j ≠ 0 ∧ ∃ ν ∈ hWeights T, d.label (d.highest-ν) = j := by
  classical
  rw [indices,Finset.mem_erase,Set.Finite.mem_toFinset,mem_image]

theorem System.positive (d : System G T W) (m : j ∈ d.indices) : 0 < d.height j := by
  obtain ⟨n,ν,b,rfl⟩ := d.index.mp m
  rw [d.eval,LinearMap.sub_apply]
  exact sub_pos.mpr ((d.exposed.bound _ b).lt_of_ne
    (fun e => n (((d.exposed.on_face _ b).mpr e).2)))

theorem System.enter (d : System G T W) (e : d.label (d.highest-ν) = j) :
    hSpace T ν ≤ d.row j := by
  intro x m
  by_cases n : x = 0
  · rw [n]; exact Submodule.zero_mem _
  exact in_face (S := level d.highest d.label j) (μ := ν) ⟨mem_weights.mpr ⟨_,m,n⟩,e⟩ m

theorem System.missing (d : System G T W) (p : 0 < d.height j) (m : j ∉ d.indices) :
    d.row j = ⊥ := by
  refine bot_unique (face_le fun ν a => ?_)
  exact (m (d.index.mpr ⟨fun h => p.ne (by rw [h,map_zero]),ν,a⟩)).elim

theorem System.orthogonal (d : System G T W) (n : j ≠ l) : d.row j ≤ (d.row l)ᗮ := by
  refine face_le fun ν b => off_face d.torus.toCommuting fun a => ?_
  exact n (b.2.symm.trans a.2)

end QINilpotent.PaperII.Loss
