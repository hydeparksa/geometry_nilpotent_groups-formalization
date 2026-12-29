module

public import QINilpotent.PaperII.NeutralGroup.Antiunitary

/-! Paper II §12, mult:orientation. The long sign is represented
by the determinant on the long line. The determinant on the short
space is its power in the complex dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)
    {R : Module.End ℝ (rootSpace G T (-α))}
    {L : Module.End ℝ (rootSpace G T (-(α+α)))}

theorem det_minus_id {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] :
    LinearMap.det (-1 : Module.End ℝ U) = (-1 : ℝ) ^ finrank ℝ U := by
  rw [← neg_one_smul ℝ (1 : Module.End ℝ U),LinearMap.det_smul,map_one,mul_one]

theorem Pair.orientation (h : Symmetry d.system R L) :
    (multiplicity G (α+α) = 1 →
      LinearMap.det R = LinearMap.det L ^ (multiplicity G α / 2)) ∧
    (1 < multiplicity G (α+α) → LinearMap.det R = 1) := by
  constructor
  · intro r
    rcases d.character r h with ⟨e,_,B,b,f⟩|⟨e,j⟩
    · rw [← f,action_det,e,map_one,one_pow]
    · have p : finrank ℝ (rootSpace G T (-(α+α))) = 1 := r
      rw [e,det_minus_id,p,pow_one]
      exact d.anti_det r h.short j
  · intro r
    obtain ⟨B,b,e⟩ := d.realisation h (by omega)
    rw [← e,action_det]

theorem Pair.short_lift (h : Symmetry d.system R L) :
    (∃ B, ∃ b : B ∈ connected G T, action d.closed b α = R) ↔
      (multiplicity G (α+α) = 1 → L = 1) := by
  refine ⟨?_,d.realisation h⟩
  rintro ⟨B,b,rfl⟩ r
  have t := d.symmetry b
  have e : L = action d.closed b (α+α) := by
    apply LinearMap.ext
    intro z
    apply d.system.injective d.pos
    have g := (h.intertwine z).symm.trans (t.intertwine z)
    have l := congrArg (fun W => W * action d.closed (connected_adj b) α) g
    rw [mul_assoc,mul_assoc,action_inverse,mul_one,mul_one] at l
    exact l
  rcases long_sign r h.long with k|k
  · exact k
  have p := action_det d.closed (α+α) b
  rw [← e,k,det_minus_id,show finrank ℝ (rootSpace G T (-(α+α))) = 1 from r,pow_one] at p
  norm_num at p

end QINilpotent.PaperII.DoubleWall
