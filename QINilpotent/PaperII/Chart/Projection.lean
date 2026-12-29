module

public import QINilpotent.PaperII.Chart.Local

/-! The retraction kills every strictly negative direction.
Any lower exponential thus gives a transverse plane with a canonical
graph map. -/
@[expose] public section
namespace QINilpotent.PaperII.Chart
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic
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

theorem projection (t : Torus G T) (f : Exposes H r S) (m : X ∈ lowering G H) :
    (faceSpace S).starProjection * exp X = (faceSpace S).starProjection := by
  let Z := H.val + (-r) • (1 : V →L[ℝ] V)
  have c := f.contract t.toCommuting
  have e (s : ℝ) : flow Z s * exp X = exp (turn H.val X s) * flow Z s := by
    unfold Z
    rw [flow_shift,smul_mul_assoc,exp_turn,mul_smul_comm]
  have v := c.mul_const (exp X)
  change Tendsto (fun s => flow Z s * exp X) atTop _ at v
  simp only [e] at v
  exact tendsto_nhds_unique v (by simpa only [one_mul] using (contract_exp m).mul c)

theorem project (t : Torus G T) (f : Exposes H r S) (m : X ∈ lowering G H) (x : V) :
    (faceSpace S).orthogonalProjectionOnto (exp X x) =
      (faceSpace S).orthogonalProjectionOnto x := Subtype.ext (DFunLike.congr_fun (projection t f m) x)

theorem transverse (t : Torus G T) (f : Exposes H r S) (m : X ∈ lowering G H) :
    Transverse (faceSpace S) (push (exp X) (faceSpace S)) := by
  have d (v : faceSpace S) : (faceSpace S).orthogonalProjectionOnto (exp X v.val) = v := by
    rw [project t f m]
    exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr v.property)
  constructor
  · rintro ⟨_,v,hv,rfl⟩ ⟨_,w,hw,rfl⟩ e
    have q : (⟨v,hv⟩ : faceSpace S) = ⟨w,hw⟩ := (d ⟨v,hv⟩).symm.trans (e.trans (d ⟨w,hw⟩))
    exact Subtype.ext (congrArg (fun y : V => exp X y) (congrArg Subtype.val q))
  · intro x
    exact ⟨⟨_,x.val,x.property,rfl⟩,d x⟩

end QINilpotent.PaperII.Chart
