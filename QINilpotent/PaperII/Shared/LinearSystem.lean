module

public import QINilpotent.PaperII.Shared.InvariantReduction

/-! Paper II §2, red:minimal. After invariant descent, the contact
equations of the normalised map are linear. The commutator is written
as a difference of two iterated horizontal derivatives. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {B : G ≃ G} {K J : ℝ≥0}

open MeasureTheory Measure
variable {R : Triple V Z}

noncomputable def horizontalD (P : Horizontal e D V) (v : V) (f : G → Z) (x : G) :=
  deriv (fun s => f (path P x v s)) 0

theorem alongDeriv.value {v : V} {f d : G → Z} (h : alongDeriv P f v d) :
    horizontalD P v f = d := by
  funext x
  unfold horizontalD path
  simpa only [zero_smul,Horizontal.lift,map_zero,e.zero,mul_one] using (h x 0).deriv

structure HorizontalSystem (P : Horizontal e D V) (R : Triple V Z)
    (u : G → V) (w : G → V →ₗ[ℝ] Z) (z : G → Z) : Prop where
  second : ∀ a v, alongDeriv P (fun x => w x a) v (fun x => -R.T a v (u x))
  third : ∀ a, alongDeriv P z a (fun x => -w x a)

theorem HorizontalSystem.commutator {u : G → V} {w : G → V →ₗ[ℝ] Z} {z : G → Z}
    (sys : HorizontalSystem P R u w z) (v y : V) (x : G) :
    horizontalD P v (horizontalD P y z) x - horizontalD P y (horizontalD P v z) x =
      R.T (u x) v y := by
  have two (a b : V) : horizontalD P a (horizontalD P b z) x = R.T b a (u x) := by
    rw [(sys.third b).value]
    have d : alongDeriv P (fun g => -w g b) a (fun g => R.T b a (u g)) :=
      fun g t => by simpa only [neg_neg] using! ((sys.second b a g t).neg)
    rw [d.value]
  rw [two,two]
  have h := R.cyclic (u x) v y
  rw [R.skew y (u x) v] at h
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  exact sub_eq_iff_eq_add.mpr h.symm

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {E : Submodule ℝ V}

namespace Truncation
variable (U : Truncation P R) (M : Grading T D)

include M in
theorem linear_system (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (hs : R.first = ⊥) (gen : generates P) (lower : smallerLeaves P R)
    (ha : ∀ᵐ x ∂μ, ∃ g : V ≃ₗ[ℝ] V, blockAt P B x g.toLinearMap ∧ E.map g.toLinearMap = E ∧
       ∃ k : Z ≃ₗ[ℝ] Z, ∀ u v w, R.T (g u) (g v) (g w) = k (R.T u v w))
    (id : blockAt P B 1 LinearMap.id) (ne : E ≠ ⊥) (proper : E ≠ ⊤) :
    HorizontalSystem P R (fun x => P.p (B x) - P.p x)
      (fun x => (U.w (x⁻¹ * B x)).toLinearMap) (fun x => U.z (x⁻¹ * B x)) := by
  let autos := {g : V ≃ₗ[ℝ] V | E.map g.toLinearMap = E ∧
    ∃ k : Z ≃ₗ[ℝ] Z, ∀ u v w, R.T (g u) (g v) (g w) = k (R.T u v w)}
  have contain : ∀ᵐ x ∂μ, ∃ g ∈ autos, blockAt P B x g.toLinearMap := by
    apply ha.mono
    rintro x ⟨g,bg,ib⟩
    exact ⟨g,ib,bg⟩
  have inc := U.reduce_invariant M hf hi one hs gen lower autos (fun _ hg => hg.2)
    contain id (E := E) (fun _ hg => hg.1) ne proper
  let u := fun x => P.p (B x) - P.p x
  let w := fun x => (U.w (x⁻¹ * B x)).toLinearMap
  let z := fun x => U.z (x⁻¹ * B x)
  let N := errors P B LinearMap.id
  have hu (x) : u x ∈ N := Submodule.subset_span ⟨x,rfl⟩
  have hm : ∀ a ∈ N, ∀ v x, R.T a v (u x) = 0 := fun _ h v x => inc h v _ (hu x)
  have contact : ContactLines μ P R u w z := U.law.contact_map μ hf
  obtain ⟨_,lp⟩ := P.proj_lip
  have lu := (lp.comp hf).sub lp
  have he := contact.constant lu.continuous gen.top hu hm
  have unit : w 1 = 0 := by
    have eq : U.w 1 = 0 := congrArg (fun c : Coords V Z => c.2.1) U.law.unit
    simp [w,one,eq]
  refine ⟨fun a => contact.second lu.continuous (mixed_zero hu hm a),fun a => ?_⟩
  have dz := contact.third lu hu hm he a
  have eq : corrected P u w z = z := by
    funext g
    simp [corrected,unit]
  rw [eq] at dz
  simpa only [centred,unit,LinearMap.zero_apply,sub_zero] using! dz

end Truncation
end QINilpotent.PaperII
