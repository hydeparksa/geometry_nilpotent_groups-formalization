module

public import QINilpotent.PaperII.HighestGraph.Weights

/-! The entire model algebra acts on the graph. Every action can be matched by an infinitesimal automorphism of the given space. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}
namespace Frame
variable (f : Frame P U q) (d : Data M D α U) (h : Summit M D μ x) (t : μ (coroot α) = q)

def matched (x : V) : Submodule ℝ E where
  carrier := {a | ∃ A ∈ alg M, ∀ b y, (b,y) ∈ f.graph d x → (⁅a,b⁆,A y) ∈ f.graph d x}
  zero_mem' := by
    refine ⟨0,(alg M).zero_mem,fun b y _ => ?_⟩
    rw [zero_lie,zero_apply]
    exact (f.graph d x).zero_mem
  add_mem' := by
    rintro a b ⟨A,p,l⟩ ⟨B,r,m⟩
    refine ⟨A+B,(alg M).add_mem p r,fun z y g => ?_⟩
    rw [add_lie,add_apply]
    exact (f.graph d x).add_mem (l z y g) (m z y g)
  smul_mem' := by
    rintro s a ⟨A,p,l⟩
    refine ⟨s • A,(alg M).smul_mem s p,fun z y g => ?_⟩
    rw [smul_lie,smul_apply]
    exact (f.graph d x).smul_mem s (l z y g)

include h t

theorem action (m : a ∈ P.k) :
    ∃ A ∈ alg M, ∀ b y, (b,y) ∈ f.graph d x → (⁅a,b⁆,A y) ∈ f.graph d x := by
  refine f.total (f.matched d x) ?_ ?_ ?_ m
  · exact fun u => ⟨d.lower u,(d.member u).1,fun _ _ g => f.down d u g⟩
  · exact fun u => ⟨(d.lower u)†,(d.upper u).1,fun _ _ g => f.up d h t u g⟩
  · exact fun u v => ⟨_,d.closed.bracket (d.upper u).1 (d.member v).1,
      fun _ _ g => f.middle d h t u v g⟩

theorem kernel (g : (a,(0:V)) ∈ f.graph d x) : a = 0 := by
  let N := (f.graph d x).comap (LinearMap.inl ℝ E V)
  have incl : N ≤ P.P := fun _ p => f.left d (z := (_,0)) p
  have stable : ∀ a ∈ P.k, ∀ b ∈ N, ⁅a,b⁆ ∈ N := by
    intro a m b n
    obtain ⟨A,_,k⟩ := f.action d h t m
    have r := k b 0 n
    rw [map_zero] at r
    exact r
  by_contra v
  have live : N ≠ ⊥ := fun e => v (Submodule.mem_bot ℝ |>.mp
    (e ▸ (show a ∈ N from g) : a ∈ (⊥ : Submodule ℝ E)))
  exact f.joined d h t (P.simple N incl stable live f.highest)

theorem onto (m : a ∈ P.P) : ∃ y, (a,y) ∈ f.graph d x := by
  let N := (f.graph d x).map (LinearMap.fst ℝ E V)
  have incl : N ≤ P.P := by
    rintro _ ⟨z,g,rfl⟩
    exact f.left d g
  have stable : ∀ a ∈ P.k, ∀ b ∈ N, ⁅a,b⁆ ∈ N := by
    rintro a m _ ⟨⟨b,y⟩,n,rfl⟩
    obtain ⟨A,_,k⟩ := f.action d h t m
    exact ⟨_,k b y n,rfl⟩
  have live : N ≠ ⊥ := by
    have g : f.p ∈ N := ⟨_,f.start (x := x) d,rfl⟩
    intro e
    rw [e,Submodule.mem_bot] at g
    exact f.live g
  obtain ⟨⟨z,y⟩,g,rfl⟩ := P.simple N incl stable live m
  exact ⟨y,g⟩

end Frame

end QINilpotent.PaperII.RankOne
