module

public import QINilpotent.PaperII.Lifted.Chart
public import QINilpotent.PaperII.Section.Domain
public import QINilpotent.PaperII.Weak.Liouville

/-! A non-empty closed invariant set in an embedded copy of the source
is the entire image. Every horizontal line in the base lifts from it. -/
@[expose] public section
namespace QINilpotent.PaperII.Lifted
open Module Filter Topology Set
open scoped ContDiff

variable {G L V N : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [TopologicalSpace N] {π : N → G} {T : Set N} {A B : L →L[ℝ] L}
    [FiniteDimensional ℝ L] (H : Stratified e D i c) (S : Steps e i π T)

include H S

theorem relative {f : G → N} (hf : IsEmbedding f) (a : T ⊆ range f) :
    IsOpen (f ⁻¹' T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨b,U,n,hb,o,m,j⟩ := chart H S (n := f x) hx
  let g := Function.invFun f ∘ b
  have eg : f ∘ g = b := funext fun z => Function.invFun_eq (a (m z))
  have hg : Continuous g := hf.continuous_iff.mpr (eg.symm ▸ hb)
  have gj : InjOn g U := by
    intro z hz w hw h
    apply j hz hw
    rw [← eg, Function.comp_apply,Function.comp_apply,h]
  have u := Section.image_chart e.exp n hg.continuousOn gj
  have z : g 0 = x := hf.injective ((congrFun eg 0).trans o)
  rw [z] at u
  refine mem_of_superset u ?_
  rintro _ ⟨w,_,rfl⟩
  change (f ∘ g) w ∈ T
  rw [eg]
  exact m w

theorem whole {f : G → N} (hf : IsEmbedding f) (a : T ⊆ range f)
    (b : IsClosed T) (c : T.Nonempty) : T = range f := by
  have : ConnectedSpace G := e.exp.surjective.connectedSpace e.exp.continuous
  have cl : IsClopen (f ⁻¹' T) := ⟨b.preimage hf.continuous,relative H S hf a⟩
  obtain ⟨n,hn⟩ := c
  obtain ⟨x,rfl⟩ := a hn
  have top := cl.eq_univ ⟨x,hn⟩
  exact Subset.antisymm a (range_subset_iff.mpr fun y =>
    show y ∈ f ⁻¹' T by rw [top]; exact mem_univ _)

theorem onto (c : T.Nonempty) : π '' T = univ := by
  have line (x : G) (h : x ∈ π '' T) (v : V) : x * e.exp (i v) ∈ π '' T := by
    obtain ⟨n,m,rfl⟩ := h
    exact ⟨_,S.stay v 1 n m,by rw [S.proj,one_smul]⟩
  have eq (v : V) (x : G) : (x * H.horizontal.lift v ∈ π '' T) = (x ∈ π '' T) := by
    change (x * e.exp (i v) ∈ π '' T) = _
    apply propext
    exact ⟨fun h => by simpa [e.neg] using line _ h (-v),fun h => line x h v⟩
  obtain ⟨x,h⟩ := c.image π
  have k := H.generates.constant (f := fun z => z ∈ π '' T) eq
  exact eq_univ_of_forall fun y => (k y).symm ▸ ((k x) ▸ h)

end QINilpotent.PaperII.Lifted
