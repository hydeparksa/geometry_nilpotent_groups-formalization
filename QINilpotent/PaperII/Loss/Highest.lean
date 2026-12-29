module

public import QINilpotent.PaperII.Loss.Coordinates

/-! For the highest face a row is either the full lowering
root space or zero. This uses the norm identity, including in the
presence of weight multiplicity. -/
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

theorem full_top (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T)) :
    (full c u k).row 0 = hSpace T μ := by rw [full_row,sub_zero]

theorem full_active (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T))
    (h : α ∈ active G D μ) : (full c u k).part α = rootSpace G T (-α) := by
  let d := full c u k
  have b : d.band α = rootSpace G T (-α) := full_band c u k α
  rw [← b]
  refine le_antisymm (d.part_le _) (fun X x => ⟨x,?_⟩)
  intro Y y
  have z : Y = 0 := by
    obtain ⟨v,m,n⟩ := mem_weights.mp u.occurs
    by_contra q
    exact c.move (u.highest G) h (b.le y.1) q m n
      (y.2 v (by rw [show d.row 0 = _ from full_top c u k]; exact m))
  rw [z,map_zero]

theorem full_inactive (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T))
    (s : 0 < α D) (h : α ∉ active G D μ) : (full c u k).part α = ⊥ := by
  let d := full c u k
  have b : d.band α = rootSpace G T (-α) := full_band c u k α
  refine bot_unique fun X x => ?_
  have n : X = 0 := by
    by_contra z
    have m := b.le (d.part_le α x)
    refine z (d.separate x fun y a => c.kill (u.highest G)
      ⟨s,mem_adjointWeights.mpr ⟨_,m,z⟩⟩ h m ?_)
    rwa [full_top] at a
  rw [n]
  exact Submodule.zero_mem _

theorem full_parameter (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T))
    (a : (full c u k).indices) : (full c u k).part a.val ≠ ⊥ ↔ a.val ∈ active G D μ := by
  have h : 0 < a.val D := (full c u k).positive a.property
  exact ⟨fun n => of_not_not fun z => n (full_inactive c u k h z),
    fun b => by rw [full_active c u k b]; exact b.1.2⟩

end QINilpotent.PaperII.Loss
