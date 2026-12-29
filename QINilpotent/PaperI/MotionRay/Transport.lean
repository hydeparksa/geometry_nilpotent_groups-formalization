module

public import QINilpotent.PaperI.MotionRay.Letters

/-! Two flow gains from a single alternating form, with no rationality restriction on the powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable {m w} {L : Type*} [TopologicalSpace G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {a b : ℝ} {v : U}
namespace Along
variable (u : m.Along e X v) [FiniteDimensional ℝ U]
include u

theorem transport [Group.IsNilpotent G] {z : U} (s : m.Along e Y z)
    {M N : Submodule ℝ U} (le : M ≤ N)
    (kill : ∀ i ∈ M, ∀ j ∈ N, B i j = 0) (kv : ∀ i ∈ M, B i v = 0)
    (ha : 0 < a) (ha' : a < 1)
    (hx : ModCost μ a M (fun t => m.f (e.exp (t • X))))
    (hy : ModCost μ a N (fun t => m.f (e.exp (t • Y))))
    (lx : Little (moments (fun t : ℝ => m.row (B.flip z) (e.exp (t • X)))))
    (ly : Little (moments (fun t : ℝ => m.row (B.flip v) (e.exp (t • Y))))) :
    Below 1 (moments (fun t : ℝ => m.row (B.flip z) (e.exp (t • X)))) ∧
    Below 1 (moments (fun t : ℝ => m.row (B.flip v) (e.exp (t • Y)))) := by
  let A := Submodule.span ℝ ({v} : Set U)
  have hz : B v v = 0 := by linarith [m.skew v v]
  have hi : ∀ i ∈ A, ∀ j ∈ A, B i j = 0 := by
    intro i hi j hj
    obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp hi
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hj
    simp [hz]
  have hk : ∀ i ∈ M, ∀ j ∈ A ⊔ N, B i j = 0 := by
    intro i hi j hj
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hj
    obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_add,map_smul,kv i hi,kill i hi y hy,smul_zero,zero_add]
  let w : TwoScales B := ⟨A,M,N,a,(1+a)/2,ha,by linarith,by linarith,le,hi,hk⟩
  have long := u.long (w := w) (Submodule.subset_span (mem_singleton v)) hx
  have short := s.short (w := w) hy
  exact ⟨long.gain (b := w.b) zero_lt_one rfl short z (fun _ => s.mark _) lx,
    short.gain (b := 1) w.positive (add_comm _ _) long v (fun _ => u.mark _) ly⟩

end Along
end Motion

end QINilpotent.PaperI.Scaling
