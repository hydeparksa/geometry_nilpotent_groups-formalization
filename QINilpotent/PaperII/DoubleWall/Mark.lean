module

public import QINilpotent.PaperII.DoubleWall.Pair

/-! Paper II §12, first step of mult:simple. If the mark
were two, a long lowering would span the bottom line. This is
exactly the forbidden evaluation in the proof of mult:wall. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Pair G D α}

variable (d : Pair G D α)
include d

theorem Pair.mark_even (g : Generated G D μ) : ∃ n : ℕ, μ (coroot α) = 2 * n := by
  obtain ⟨n,h⟩ := g.mark d.long
  exact ⟨n,by rw [double_coroot α,map_smul,h,smul_eq_mul]⟩

theorem Pair.long_active (g : Generated G D μ) (a : α ∈ active G D μ) :
    α + α ∈ active G D μ := by
  have p := (g.active_iff d.short).mp a
  rw [double_coroot α,map_smul,smul_eq_mul] at p
  exact (g.active_iff d.long).mpr (by linarith)

theorem Pair.not_two (g : Generated G D μ) (a : α ∈ active G D μ)
    (l : finrank ℝ (hSpace T μ) = 1) : μ (coroot α) ≠ 2 := by
  intro h
  obtain ⟨x,m,n⟩ := mem_weights.mp g.highest.occurs
  obtain ⟨Z,z,k⟩ := mem_adjointWeights.mp d.long.2
  have b : Z x ∈ hSpace T (μ-(α+α)) := by
    rw [sub_eq_add_neg]
    exact root_shift z m
  have u := g.move g.highest (d.long_active g a) z k m n
  have r := (mirror_size d.toChamber d.short μ).trans l
  rw [mirror,h,two_smul] at r
  apply Wall.second g d.short (by rw [h]; norm_num) m n
  intro y t
  rw [line_eq b u r] at t
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp t
  exact ⟨_,Submodule.smul_mem _ s z,rfl⟩

theorem Pair.mark_ge_four (g : Generated G D μ) (a : α ∈ active G D μ)
    (l : finrank ℝ (hSpace T μ) = 1) : 4 ≤ μ (coroot α) := by
  obtain ⟨n,e⟩ := d.mark_even g
  have p := (g.active_iff d.short).mp a
  have k := d.not_two g a l
  have low : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at e
    · linarith
    exact k e
  linarith [show (2 : ℝ) ≤ n by exact_mod_cast low]

end QINilpotent.PaperII.DoubleWall
