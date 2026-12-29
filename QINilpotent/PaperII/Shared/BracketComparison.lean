module

public import QINilpotent.PaperII.Shared.ShiftComparison

/-! Conclusion of red:shift. A commutator of two horizontal elements
represents the prescribed degree-two bracket modulo higher layers.
Its membership in the normal core allows comparison at all base points. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open MeasureTheory Measure
variable {R : Triple V Z} {a : V →ₗ[ℝ] V}

theorem swap_vertical (P : Horizontal e D V) (x y : G) : P.p (swapFactor x y) = 0 := by
  rw [swapFactor,P.add,P.inv,P.add,P.add,add_comm (P.p y),neg_add_cancel]

theorem secondLaw.swap (law : secondLaw S R) (x y : G) (v : V) :
    S.read (swapFactor x y) v = R.T v (P.p y) (P.p x) := by
  have eq := law (x*y) (swapFactor x y) v
  rw [swapFactor,mul_inv_cancel_left,law,law] at eq
  have hz : P.p ((x*y)⁻¹*(y*x)) = 0 := swap_vertical P x y
  rw [hz,map_zero,smul_zero,add_zero,R.skew v (P.p x),smul_neg,add_comm (S.read y v)] at eq
  have aux := (sub_eq_iff_eq_add'.mpr eq).symm
  rw [swapFactor,aux]
  have half (z : Z) : (1/2 : ℝ) • z + (1/2 : ℝ) • z = z := by
    rw [← add_smul,show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
  refine Eq.trans ?_ (half _)
  abel

theorem generates.project (gen : generates P) (lift : ∀ v, A (P.lift v) = P.lift (a v))
    (x : G) : P.p (A x) = a (P.p x) := by
  have hx : x ∈ Subgroup.closure (P.lines ⊤).generators := by
    rw [show Subgroup.closure (P.lines ⊤).generators = ⊤ from gen]
    exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | one => rw [map_one,P.one,map_zero]
  | mem y hy =>
    obtain ⟨v,_,rfl⟩ := (P.mem_generators ⊤).mp hy
    rw [lift,Horizontal.lift,Horizontal.lift,P.proj,P.proj]
  | mul x y _ _ hx hy => rw [map_mul,P.add,hx,hy,P.add,map_add]
  | inv x _ hx => rw [map_inv,P.inv,hx,P.inv,map_neg]

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [IsTopologicalGroup H] [T2Space H]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {E : Submodule ℝ V} {o : G}

namespace ComparisonData

theorem comparison (data : ComparisonData C μ R E B) (M : Grading T D)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (block : blockAt P B o a) (g : G) : P.p (B g) - a (P.p g) ∈ R.comparison E := by
  obtain ⟨_,_,_,all⟩ := normal_closure T hf hi data.blocks
  have inv := all o a block
  obtain ⟨A,hl,graded,lift⟩ := block
  have proj := data.gen.project lift
  intro y z hz
  obtain ⟨x,hx⟩ := (hl.bijective hf hi).2 (P.lift y)
  rw [← inv] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  have core := data.horizontal_commutator hf hi hl graded M v hv x
  have zp : P.p (A (swapFactor x (P.lift v))) = 0 := by
    rw [proj,swap_vertical,map_zero]
  have eq := identified.bracket core zp g
  have map : A (swapFactor x (P.lift v)) = swapFactor (P.lift y) (P.lift (a v)) := by
    simp only [swapFactor,map_mul,map_inv,hx,lift]
  rw [map,data.product.second.swap,data.product.second.swap,proj] at eq
  have pr (v : V) : P.p (P.lift v) = v := P.proj v
  rw [pr,pr] at eq
  rw [R.skew,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,eq,sub_self,neg_zero]

end ComparisonData
end QINilpotent.PaperII
