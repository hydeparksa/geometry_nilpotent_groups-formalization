module

public import QINilpotent.PaperI.TransportFixed.Moments
public import QINilpotent.PaperI.MarkRows.Representative

/-! Evaluation of bilinear readings on fields. Each field is given by its scalar rows. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {x y z : Values U (Hilbert μ)}
    {B C : U →ₗ[ℝ] Dual ℝ U} {l m : Dual ℝ U}

def Well (x : Values U (Hilbert μ)) : Prop := ∀ l, Good (x l)

theorem Well.add (h : Well x) (k : Well y) : Well (x+y) := fun l => (h l).add (k l)
theorem Well.sub (h : Well x) (k : Well y) : Well (x-y) := fun l => (h l).sub (k l)
theorem Well.smul (h : Well x) (c : ℝ) : Well (c • x) := fun l => (h l).smul c

theorem Well.push (h : Well x) (f : Module.End ℝ U) : Well (Mark.push f x) :=
  fun l => h (l.comp f)

variable {G : Type*} [Group G] {S : Action G (Hilbert μ)}

noncomputable def rot (S : Action G (Hilbert μ)) (g : G) (f : Module.End ℝ U)
    (x : Values U (Hilbert μ)) := (S.T g).toLinearMap.comp (push f x)

theorem rot_apply (g : G) (f : Module.End ℝ U) (x : Values U (Hilbert μ)) (l : Dual ℝ U) :
    rot S g f x l = S.T g (x (l.comp f)) := rfl

theorem Well.rot (h : Well x) (P : Spatial S) (g : G) (f : Module.End ℝ U) :
    Well (Transport.rot S g f x) := fun l => (h (l.comp f)).shift P g

variable [FiniteDimensional ℝ U]

noncomputable def bi (B : U →ₗ[ℝ] Dual ℝ U) (x y : Values U (Hilbert μ)) : Hilbert μ :=
  ∑ i, product (x ((finBasis ℝ U).coord i)) (y (B (finBasis ℝ U i)))

theorem Well.bi (h : Well x) (k : Well y) (B : U →ₗ[ℝ] Dual ℝ U) : Good (Transport.bi B x y) :=
  Good.sum _ fun _ _ => (h _).product (k _)

theorem bi_real (B : U →ₗ[ℝ] Dual ℝ U) (h : Well x) (k : Well y)
    {p q : Ω → U} (a : Realises x p) (b : Realises y q) :
    ⇑(bi B x y) =ᵐ[μ] fun ω => B (p ω) (q ω) := by
  let c := finBasis ℝ U
  have he (u v : U) : B u v = ∑ i, c.coord i u * B (c i) v := by
    conv => lhs; rw [← c.sum_repr u]
    simp only [_root_.map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      Basis.coord_apply,smul_eq_mul]
  let w i := product (x (c.coord i)) (y (B (c i)))
  have ht (i) : ⇑(w i) =ᵐ[μ] fun ω => c.coord i (p ω) * B (c i) (q ω) :=
    (product_ae (h _).all (k _).all).trans ((a _).mul (b _))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ w,ae_all_iff.mpr ht] with ω ho e
  change (∑ i, w i) ω = _
  rw [ho,he]
  exact Finset.sum_congr rfl fun i _ => e i

theorem bi_ae (B : U →ₗ[ℝ] Dual ℝ U) (h : Well x) (k : Well y) :
    ⇑(bi B x y) =ᵐ[μ] fun ω => B (rep x ω) (rep y ω) := bi_real B h k (rep_real _) (rep_real _)

theorem bi_rot (h : Well x) (k : Well y) (P : Spatial S) (g : G) (f : Module.End ℝ U)
    (eq : ∀ u v, B (f u) (f v) = C u v) :
    bi B (rot S g f x) (rot S g f y) = S.T g (bi C x y) := by
  have a (x : Values U (Hilbert μ)) : Realises (rot S g f x) (fun ω => f (rep x (P.shift g ω))) :=
    fun l => (P.apply g _).trans ((P.mp g).quasiMeasurePreserving.ae_eq_comp
      (rep_real x (l.comp f)))
  apply Lp.ext
  refine (bi_real B (h.rot P g f) (k.rot P g f) (a _) (a _)).trans ?_
  have t := (P.apply g (bi C x y)).trans ((P.mp g).quasiMeasurePreserving.ae_eq_comp (bi_ae C h k))
  refine EventuallyEq.trans ?_ t.symm
  exact Eventually.of_forall fun _ => eq _ _

end QINilpotent.PaperI.Transport
