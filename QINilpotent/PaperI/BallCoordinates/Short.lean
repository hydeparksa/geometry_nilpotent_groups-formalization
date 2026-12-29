module

public import QINilpotent.PaperI.BallCoordinates.Roots

/-! Word bounds in a whole neighbourhood of any graded point. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}

theorem word_length (hb : B ∈ 𝓝 (1 : G)) {f : ℝ × L → L} (w : P.Word f) (z : L) :
    ∃ k : ℕ, ∀ᶠ u in 𝓝 z, ∀ n : ℕ, P.atScale n (f (dy n,u)) ∈ B^(k*2^n) := by
  induction w with
  | @ray x a ha =>
    obtain ⟨k,h⟩ := P.letter hb (a z • x)
    refine ⟨k,?_⟩
    filter_upwards [((ha.continuous.tendsto z).smul_const x).eventually h] with u hu n
    simpa only [map_smul] using hu n
  | join _ _ ih ik =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := ik
    refine ⟨j+k,?_⟩
    filter_upwards [hj,hk] with u hu hv n
    rw [atScale,Cocycle.arg_prod P (dy_pos _).ne',add_mul,pow_add]
    exact Set.mul_mem_mul (hu _) (hv _)

theorem short (hb : B ∈ 𝓝 (1 : G)) (x : L) :
    ∃ k : ℕ, ∀ᶠ z : ℕ × L in atTop ×ˢ 𝓝 x, P.atScale z.1 z.2 ∈ B^(k*2^z.1) := by
  obtain ⟨f,w,η,cη,he⟩ := P.word_near x
  obtain ⟨k,hk⟩ := P.word_length hb w (η (0,x))
  have t : Tendsto (fun z : ℕ × L => (dy z.1,z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (0,x)) :=
    (dy_small.comp tendsto_fst).prodMk_nhds tendsto_snd
  refine ⟨k,?_⟩
  filter_upwards [t.eventually he, (cη.tendsto.comp t).eventually hk] with z hz hu
  have hh := hu z.1
  simp only [Function.comp_def] at hh
  rwa [hz] at hh

theorem point_short (hb : B ∈ 𝓝 (1 : G)) (x : L) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, P.atScale n x ∈ B^(k*2^n) := by
  obtain ⟨k,hk⟩ := P.short hb x
  have t : Tendsto (fun n : ℕ => (n,x)) atTop (atTop ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact ⟨k,t.eventually hk⟩

end Split

end QINilpotent.PaperI.Scaling
