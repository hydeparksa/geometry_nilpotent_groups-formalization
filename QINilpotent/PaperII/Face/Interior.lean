module

public import QINilpotent.PaperII.Face.Minimal

/-! The leading weight on the smallest face satisfies every strict
supporting inequality there. This is the relative-interior argument
without choosing a decomposition of a chain into bracket words. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {x : cycles e D n j}

def InteriorWeight (S : Set (T →ₗ[ℝ] ℝ)) (j : ℕ) (ν : T →ₗ[ℝ] ℝ) :=
  ∀ Z : T, ∀ s : ℝ, (∀ μ ∈ S, μ Z ≤ s) → (∃ μ ∈ S, μ Z < s) → ν Z < (j:ℝ)*s

variable {ρ : Rep (fullGroup H.horizontal) W} {u w : W} {Y₁ : T}

theorem leading_value (t : Torus (fullGroup H.horizontal) T)
    (f : Exposes Y r S) (a : Carried ρ M (faceSpace S) j u)
    (l : Leading ρ Y₁ ν u w) : ν Y = (j:ℝ)*r := by
  have g : ρ.d Y.val u = ((j:ℝ)*r) • u :=
    a.scales (t.le Y.property) fun _ hx => f.eigen hx
  have eq := ContinuousLinearMap.adjoint_inner_right (ρ.d Y.val) w u
  rw [ρ.symmetric t Y,mem_weight_rep.mp l.eigen Y,g,real_inner_smul_left,real_inner_smul_right] at eq
  exact mul_right_cancel₀ l.pair.ne' eq.symm

theorem interior_weight (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S) (a : Smallest S)
    {w : classes H q n j} (b : w ∈ weight ((representation p h n j).axis T) ν) (hw : w ≠ 0)
    (hj : 2 ≤ j) (v : ν Y = (j:ℝ)*r) : InteriorWeight S j ν := by
  intro Z s le lt
  obtain ⟨u,hu,g⟩ := tilt t f Z s le
  have ssub : {μ ∈ S | μ Z = s} ⊂ S := by
    obtain ⟨μ,m,d⟩ := lt
    exact ⟨fun _ h => h.1,fun k => d.ne (k m).2⟩
  have z := strict_bound p h t g (a.small ssub g) b hw hj
  rw [map_add,map_smul,smul_eq_mul,v] at z
  exact lt_of_mul_lt_mul_left (by linarith : u * ν Z < u * ((j:ℝ)*s)) hu.le

omit [FiniteDimensional ℝ V] in
theorem Smallest.nonempty (a : Smallest S) : S.Nonempty := by
  by_contra g
  have eq : faceSpace S = ⊥ := eq_bot_iff.mpr (face_le fun μ m => (g ⟨μ,m⟩).elim)
  have d := a.large
  rw [eq] at d
  norm_num at d

omit [FiniteDimensional ℝ V] in
theorem InteriorWeight.positive (f : InteriorWeight S j ν) (a : S.Nonempty)
    (b : ∀ μ ∈ S, 0 < μ Z) : 0 < ν Z := by
  have neg : ∀ μ ∈ S, μ (-Z) < 0 := fun μ m => by rw [map_neg]; exact neg_neg_of_pos (b μ m)
  obtain ⟨μ,m⟩ := a
  simpa using f (-Z) 0 (fun μ k => (neg μ k).le) ⟨μ,m,neg μ m⟩

end QINilpotent.PaperII.Face
