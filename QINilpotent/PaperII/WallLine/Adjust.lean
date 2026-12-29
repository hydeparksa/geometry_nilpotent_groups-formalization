module

public import QINilpotent.PaperII.WallLine.Stationary

/-! A second maximisation in the centraliser of the torus.
The remaining alternative is reversal of a one-dimensional root
space by a representative preserving the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Data G D μ α}

def fixesT (T : Submodule ℝ (V →L[ℝ] V)) (A : V →L[ℝ] V) :=
  ∀ H : T, rot A H.val = H.val

theorem fixesT.closed (T : Submodule ℝ (V →L[ℝ] V)) :
    IsClosed {A | fixesT T A} := by
  rw [show {A | fixesT T A} = ⋂ H : T, {A | rot A H.val = H.val} by
    ext; simp [fixesT]]
  exact isClosed_iInter fun _ => isClosed_eq (rot_cont _) continuous_const

theorem fixesT.normal (h : fixesT T A) (a : A ∈ operators (K G)) : Normalises G T A :=
  ⟨a,fun X x => (h ⟨X,x⟩).symm ▸ x⟩

theorem fixesT.trivial (h : fixesT T A) (a : A ∈ operators (K G)) (ν : T →ₗ[ℝ] ℝ) :
    (h.normal a).twist ν = ν := by
  ext H
  have e := (h.normal a).twist_onT ν H
  rwa [show (h.normal a).onT H = H from Subtype.ext (h H)] at e

namespace Data
variable (d : Data G D μ α)
include d

theorem vary (z : Z ∈ rootSpace G T (-α)) (v : UnitLowering G α Y) (s : ℝ) :
    flow (rotation α Z Y) s ∈ MatrixGroup.principal (Face.stabiliser G (piece μ {α})) ∧
      fixesT T (flow (rotation α Z Y) s) := by
  have r := (Strings.neutral d.toChamber d.ne z v.1).1
  have k := skew_adj d.toChamber d.ne z v.1
  obtain ⟨H,o⟩ := outside d.toChamber d.single
  refine ⟨(Envelope.closed d.closed _).line_principal (skew_mem d.closed r.1 k
    (Chart.nonnegative d.torus (d.exposes o) r (by simp)).2) s,?_⟩
  intro L
  let R := rotation α Z Y
  rw [rot_eq,adj_flow,k,show flow (-R) s = flow R (-s) by rw [flow,flow,smul_neg,neg_smul]]
  exact Strings.fixed ((mem_neutral.mp r).2 _ L.property) s

theorem adjust (u : UnitLowering G α X) (v : UnitLowering G α Y) :
    ∃ B ∈ MatrixGroup.principal (Face.stabiliser G (piece μ {α})),
      fixesT T B ∧ (rot B Y = X ∨
      (rot B Y = -X ∧ ∀ Z ∈ rootSpace G T (-α), Z = dot α Z X • X)) := by
  have c := (compact_component d.closed (piece μ {α})).inter_right (fixesT.closed T)
  have f := (frob X).continuous_of_finiteDimensional.comp (rot_cont Y)
  obtain ⟨B,⟨b,h⟩,m⟩ := c.exists_isMaxOn ⟨1,principal_one _,fun _ => rot_one _⟩ f.continuousOn
  have a := (member.mp (principal_sub _ b)).1
  have w := d.rotate (h.normal a) (h.trivial a α) v
  refine ⟨B,b,h,d.parallel u w ?_⟩
  intro Z z s
  obtain ⟨p,q⟩ := d.vary z w s
  have l := m (a := flow (rotation α Z (rot B Y)) s * B)
    ⟨principal_mul p b,fun H => by rw [rot_mul,h H,q H]⟩
  let R := rotation α Z (rot B Y)
  change frob X (rot (flow R s * B) Y) ≤ frob X (rot B Y) at l
  have k : R† = -R := skew_adj d.toChamber d.ne z w.1
  rwa [rot_mul,rot_eq (flow R s),adj_flow,k,show flow (-R) s = flow R (-s)
    by rw [flow,flow,smul_neg,neg_smul]] at l

end Data

end QINilpotent.PaperII.WallLine
