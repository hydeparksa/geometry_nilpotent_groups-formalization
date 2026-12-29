module

public import QINilpotent.PaperII.Loss.Filtration

/-! A uniform finite exponential on the entire slice.
Each operator increases the loss by at least the smallest positive
height, whereas all occurring heights have a common upper bound. -/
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
variable {d : System G T W}

theorem System.spacing (d : System G T W) : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ d.indices, ε ≤ d.height j := by
  by_cases q : d.indices.Nonempty
  · obtain ⟨j,m,e⟩ := d.indices.exists_min_image d.height q
    exact ⟨_,d.positive m,e⟩
  exact ⟨1,zero_lt_one,fun j m => (q ⟨j,m⟩).elim⟩

theorem System.ceiling (d : System G T W) :
    ∃ r : ℝ, ∀ s, r < s → d.region (s ≤ ·) = ⊥ := by
  obtain ⟨r,h⟩ := (d.torus.finite_horizontal.image
    (fun ν => d.height (d.label (d.highest-ν)))).bddAbove
  refine ⟨r,fun s m => bot_unique (iSup_le fun a => face_le fun ν b => ?_)⟩
  have t := h (mem_image_of_mem _ b.1)
  change d.height (d.label (d.highest-ν)) ≤ r at t
  rw [b.2] at t
  exact (m.not_ge (le_trans a.property t)).elim

theorem System.power (d : System G T W) (v : d.Parameters) {ε : ℝ}
    (h : ∀ j ∈ d.indices, ε ≤ d.height j) (k : ℕ) (x : V) :
    (d.total v ^ k) x ∈ d.region ((k : ℝ)*ε ≤ ·) := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,d.everywhere]; trivial
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    exact d.portion_move v (fun a _ _ m => add_le_add m (h _ a.property)) ih

theorem System.nilpotent (d : System G T W) :
    ∃ n : ℕ, ∀ X ∈ d.slice, ∀ k ≥ n, X ^ k = 0 := by
  obtain ⟨ε,p,h⟩ := d.spacing
  obtain ⟨r,f⟩ := d.ceiling
  obtain ⟨n,m⟩ := exists_nat_gt (r/ε)
  refine ⟨n,fun X b k l => ?_⟩
  rw [← d.range] at b
  obtain ⟨v,rfl⟩ := b
  apply ContinuousLinearMap.ext
  intro x
  have z := d.power v h k x
  rw [f _ ((div_lt_iff₀ p).mp (m.trans_le (by exact_mod_cast l)))] at z
  exact z

theorem System.series (d : System G T W) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ X ∈ d.slice,
      exp X = ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • X ^ k := by
  obtain ⟨n,h⟩ := d.nilpotent
  refine ⟨n+2,by omega,fun X m => ?_⟩
  rw [exp_eq_tsum ℝ]
  apply tsum_eq_sum
  intro k a
  rw [Finset.mem_range,not_lt] at a
  rw [h _ m k (by omega),smul_zero]

end QINilpotent.PaperII.Loss
