module

public import QINilpotent.PaperII.Phase.Detection

/-! The defect of a positive coordinate vanishes. We keep
track of which defects can be realised by detected functions.
The induction requires this also after multiplication by an
arbitrary negative coordinate. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {p q f g h : ℂ → ℂ} {s : Set ℂ} {x y : ℂ} {ι : Type*}

def Realised (s : Set ℂ) (d : ℂ → ℂ) : Prop :=
  ∃ g, Tracked s g ∧ ∀ᵐ x, defect s g x = d x

def Good (s : Set ℂ) (h : ℂ → ℂ) : Prop :=
  LocallyLipschitz h ∧ ∀ p, Negative s p → Realised s (fun x => p x * defect s h x)

theorem defect_add (s : Set ℂ) (a : LocallyLipschitz f) (b : LocallyLipschitz g) :
    ∀ᵐ x, defect s (fun z => f z + g z) x = defect s f x + defect s g x := by
  filter_upwards [Primitive.ae_diff a,Primitive.ae_diff b] with z d e
  simp only [defect,fderiv_fun_add d e,add_apply]
  ring

theorem defect_sub (s : Set ℂ) (a : LocallyLipschitz f) (b : LocallyLipschitz g) :
    ∀ᵐ x, defect s (fun z => f z - g z) x = defect s f x - defect s g x := by
  filter_upwards [Primitive.ae_diff a,Primitive.ae_diff b] with z d e
  simp only [defect,fderiv_fun_sub d e,_root_.sub_apply]
  ring

theorem defect_mul (s : Set ℂ) (a : LocallyLipschitz f) (b : LocallyLipschitz g) :
    ∀ᵐ x, defect s (fun z => f z * g z) x = f x * defect s g x + g x * defect s f x := by
  filter_upwards [Primitive.ae_diff a,Primitive.ae_diff b] with z d e
  simp only [defect,fderiv_fun_mul d e,add_apply,smul_apply,smul_eq_mul]
  ring

theorem Good.tracked (a : Good s h) : Tracked s h := by
  obtain ⟨g,b,c⟩ := a.2 _ (negative_one s)
  have w : Positive s (fun x => h x - g x) := by
    refine ⟨a.1.sub b.1,?_⟩
    filter_upwards [defect_sub s a.1 b.1,c] with z u v
    rw [u,v,one_mul,sub_self]
  simpa only [sub_add_cancel] using w.tracked.add b

theorem Realised.congr (a : Realised s f) (e : ∀ᵐ x, f x = g x) : Realised s g := by
  obtain ⟨p,b,c⟩ := a
  exact ⟨p,b,EventuallyEq.trans c e⟩

theorem realised_zero (s : Set ℂ) : Realised s (fun _ => 0) := by
  have b : Positive s (fun _ => 0) :=
    ⟨(LipschitzWith.const _).locallyLipschitz,.of_forall fun x => by simp [defect]⟩
  exact ⟨_,b.tracked,b.2⟩

theorem Realised.add (a : Realised s f) (b : Realised s g) :
    Realised s (fun x => f x + g x) := by
  obtain ⟨p,m,u⟩ := a
  obtain ⟨q,n,v⟩ := b
  refine ⟨_,m.add n,?_⟩
  filter_upwards [u,v,defect_add s m.1 n.1] with x w z t
  rw [t,w,z]

theorem realised_sum {a : ι → ℂ → ℂ} (S : Finset ι) (h : ∀ i, Realised s (a i)) :
    Realised s (fun x => ∑ i ∈ S, a i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using realised_zero s
  | @insert i T hi ih => simpa [hi] using (h i).add ih

end QINilpotent.PaperII.Phase
