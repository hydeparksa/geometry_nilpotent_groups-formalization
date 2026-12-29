module

public import QINilpotent.PaperII.ShortSetup.Minimal
public import QINilpotent.PaperII.Adapted.Frame

/-! The normalised map has the identity differential. Irreducibility of every non-affine map, transported to the adapted horizontal frame, will also apply to conjugates of translations. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Adapted
universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [MeasurableSpace G] {vol : Measure G} {B : G ≃ G}

omit [IsIsometricSMul G G] in
theorem identity_limit (n : Normalised H.horizontal vol B) :
    limitAt D B 1 id := by
  obtain ⟨A,t,_,l⟩ := n.attained
  have he (x : G) : A x = x := H.generates.unique (F := A) (map_one _) (fun v x => by
    rw [map_mul,l,LinearMap.id_apply]) x
  intro u
  simpa only [he,id] using t u

omit [IsIsometricSMul G G] in
theorem not_affine (n : Normalised H.horizontal vol B) : ¬ gradedAffine D B := by
  rintro ⟨A,g,h⟩
  have eq (x) : B x = A x := by rw [h,n.one,one_mul]
  obtain ⟨x,hx⟩ := n.moved
  refine hx ((eq x).trans (tendsto_nhds_unique ?_ (identity_limit H n x)))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [rescale,n.one,inv_one,one_mul,one_mul,eq,g.graded r hr,MulEquiv.symm_apply_apply]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (b : U ≃ₗ[ℝ] V)

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem transport_irreducible (h : irreducibleBlocks H.horizontal vol B) :
    irreducibleBlocks (reframe H b).horizontal vol B := by
  intro E stable
  have hs : ∀ᵐ x ∂vol, ∀ a, blockAt H.horizontal B x a →
      (E.map b.toLinearMap).map a = E.map b.toLinearMap := by
    filter_upwards [stable] with x hx a ha
    let A := b.symm.toLinearMap.comp (a.comp b.toLinearMap)
    have hr : blockAt (reframe H b).horizontal B x A := by
      obtain ⟨F,t,u,z⟩ := ha
      refine ⟨F,t,u,fun v => ?_⟩
      change F (H.horizontal.lift (b v)) = H.horizontal.lift (b (b.symm (a (b v))))
      rw [b.apply_symm_apply,z]
    have eq : a.comp b.toLinearMap = b.toLinearMap.comp A := by ext; simp [A]
    rw [← Submodule.map_comp,eq,Submodule.map_comp,hx _ hr]
  have inj := Submodule.map_injective_of_injective (f := b.toLinearMap) b.injective
  rcases h _ hs with q|q
  · exact .inl (inj (by rw [q,Submodule.map_bot]))
  · exact .inr (inj (by rw [q,Submodule.map_top,b.range]))

end QINilpotent.PaperII.Short
