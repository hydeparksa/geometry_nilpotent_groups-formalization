module

public import QINilpotent.PaperII.Loss.Faces

/-! The operators of a single outside loss move all rows by
that loss. Conjugation by the exposing flow acts by a scalar. -/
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

def System.band (d : System G T W) (j : W) : Submodule ℝ (V →L[ℝ] V) :=
  ⨆ α : {α | d.label (-α) = j}, rootSpace G T α.val

theorem System.in_band (d : System G T W) (a : X ∈ rootSpace G T α) (e : d.label (-α) = j) :
    X ∈ d.band j := Submodule.mem_iSup_of_mem (⟨α,e⟩ : {α | d.label (-α) = j}) a

theorem System.to_lower (d : System G T W) (p : 0 < d.height j) :
    d.band j ≤ lowering G d.direction := by
  refine iSup_le fun α X h => mem_lowering ?_ h
  rwa [← α.property,d.eval,LinearMap.neg_apply,neg_pos] at p

theorem System.turn_band (d : System G T W) (m : X ∈ d.band j) (s : ℝ) :
    turn d.direction.val X s = Real.exp (s * -d.height j) • X := by
  refine Submodule.iSup_induction _ (motive := fun Z =>
    turn d.direction.val Z s = Real.exp (s * -d.height j) • Z) m ?_ ?_ ?_
  · intro α Y h
    have e := d.eval (-α.val)
    rw [α.property,LinearMap.neg_apply] at e
    rw [turn_root h,e,neg_neg]
  · rw [turn,mul_zero,zero_mul,smul_zero]
  · intro A B e f
    rw [turn,mul_add,add_mul,smul_add,← e,← f]
    rfl

theorem System.shift (d : System G T W) (m : X ∈ d.band j) (h : x ∈ d.row l) :
    X x ∈ d.row (l+j) := by
  refine Submodule.iSup_induction _ (motive := fun Z => Z x ∈ d.row (l+j)) m ?_
    (Submodule.zero_mem _) (fun _ _ u v => Submodule.add_mem _ u v)
  intro α A a
  refine face_induction (motive := fun x => A x ∈ d.row (l+j)) h ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν b y n
    refine d.enter ?_ (root_shift a n)
    rw [show d.highest - (ν + α.val) = (d.highest - ν) + -α.val by abel,
      map_add,b.2,α.property]
  intro y z p q
  rw [map_add]
  exact Submodule.add_mem _ p q

theorem System.first_row (d : System G T W) (m : X ∈ d.band j) (h : x ∈ d.row 0) :
    X x ∈ d.row j := by simpa only [zero_add] using d.shift m h

theorem full_band (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T))
    (ξ : T →ₗ[ℝ] ℝ) : (full c u k).band ξ = rootSpace G T (-ξ) := by
  refine le_antisymm (iSup_le fun α => ?_) (fun X h => (full c u k).in_band h (neg_neg _))
  have e : -α.val = ξ := α.property
  rw [neg_eq_iff_eq_neg.mp e]

end QINilpotent.PaperII.Loss
