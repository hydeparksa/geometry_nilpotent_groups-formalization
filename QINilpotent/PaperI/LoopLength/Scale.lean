module

public import QINilpotent.PaperI.LoopDefect.Drift
public import QINilpotent.PaperI.FreeModel.Universal

/-! At scale R a compact box is contained in a word ball of radius O(R). -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Geometry.Free.Model V c)
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)

omit [Fintype ι] in
theorem scale_step {s : ℝ} (hs : 1 ≤ s) {g : F.G}
    (hg : g ∈ steps F.e (fun j => F.i (v j))) :
    F.D.δ s g ∈ steps F.e (fun j => F.i (v j)) ^ ⌈s⌉₊ := by
  rcases hg with rfl | hg
  · rw [map_one,← one_pow ⌈s⌉₊]
    exact Set.pow_mem_pow one_steps
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hg
  have hs' : 0 < s := by linarith
  have hn := hs'.trans_le (Nat.le_ceil s)
  change F.D.δ s (F.e.exp (t • F.i (v j))) ∈ _
  rw [← map_smul,F.H.scale hs',map_smul F.i,map_smul F.i,smul_smul]
  have key : |s * t / (⌈s⌉₊ : ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hn,abs_mul,abs_of_pos hs',div_le_one hn]
    exact (mul_le_of_le_one_right hs'.le (abs_le.mpr ht)).trans (Nat.le_ceil s)
  have hh := Set.pow_mem_pow (n := ⌈s⌉₊)
    (mem_steps (e := F.e) (w := fun j => F.i (v j)) (j := j) key)
  rwa [F.e.nat_pow,smul_smul,mul_div_cancel₀ _ hn.ne'] at hh

omit [Fintype ι] in
theorem scale_steps {s : ℝ} (hs : 1 ≤ s) {g : F.G} {k : ℕ}
    (hg : g ∈ steps F.e (fun j => F.i (v j)) ^ k) :
    F.D.δ s g ∈ steps F.e (fun j => F.i (v j)) ^ (k * ⌈s⌉₊) := by
  induction k generalizing g with
  | zero =>
    rw [pow_zero] at hg
    rw [show g = 1 from hg,map_one,zero_mul,pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    rw [map_mul,Nat.succ_mul,pow_add]
    exact Set.mul_mem_mul (ih hx) (scale_step F v hs hy)

theorem scaled_box {B : Set F.G} (hB : IsCompact B) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ s : ℝ, 1 ≤ s → ∀ g ∈ B,
      F.D.δ s g ∈ steps F.e (fun j => F.i (v j)) ^ (k * ⌈s⌉₊) := by
  obtain ⟨k,hk⟩ := steps_compact_box F.H v hB
  refine ⟨k+1,Nat.succ_pos _,fun s hs g hg => scale_steps F v hs ?_⟩
  rw [pow_succ]
  exact ⟨g,hk hg,1,one_steps,mul_one _⟩

end QINilpotent.PaperI.Loops
