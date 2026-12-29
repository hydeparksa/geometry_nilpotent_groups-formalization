module

public import QINilpotent.PaperI.SmoothWord.Words

/-! A central filtration bounds the degree of every axis, independently of word length. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

noncomputable def mono (n : ℕ) : L →ₗ[ℝ] (ℝ → L) where
  toFun x r := r^(n+1) • x
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

def box := Submodule.span ℝ {v : ℝ → L | ∃ n y, y ∈ C.stage n ∧ v = mono n y}

theorem atom {n : ℕ} {y : L} (hy : y ∈ C.stage n) : mono n y ∈ box C :=
  Submodule.subset_span ⟨n,y,hy,rfl⟩

theorem turn {n : ℕ} {y : L} (hy : y ∈ C.stage n) (x : L) :
    (fun r => e.Ad (ray e x r) (mono n y r)) ∈ box C := by
  have ht (j : ℕ) : (e.ad x ^ j) y ∈ C.stage (n+j) := by
    induction j with
    | zero => exact hy
    | succ j ih => rw [pow_succ']; exact C.lower x ih
  have eq : (fun r => e.Ad (ray e x r) (mono n y r)) =
      ∑ j ∈ Finset.range c, (j.factorial : ℝ)⁻¹ • mono (n+j) ((e.ad x ^ j) y) := by
    funext r
    simp only [ray,mono,LinearMap.coe_mk,AddHom.coe_mk,map_smul,C.Ad_series,
      Finset.sum_apply,Pi.smul_apply,smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [show n+j+1=n+1+j by omega, pow_add,div_eq_mul_inv]
    ring
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (atom C (ht j))

theorem turn_box {v : ℝ → L} (h : v ∈ box C) (x : L) :
    (fun r => e.Ad (ray e x r) (v r)) ∈ box C := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n,y,hy,rfl⟩ := hv
    exact turn C hy x
  | zero =>
    simp only [Pi.zero_apply,map_zero]
    exact (box C).zero_mem
  | add v w _ _ hv hw =>
    simp only [Pi.add_apply,map_add]
    exact (box C).add_mem hv hw
  | smul a v _ hv =>
    simp only [Pi.smul_apply,map_smul]
    exact (box C).smul_mem a hv

theorem Axis.mem {v : ℝ → L} (h : Axis e v) : v ∈ box C := by
  obtain ⟨p,x,hp,he⟩ := h
  rw [funext he]
  clear he
  induction hp with
  | one =>
    simp only [Pi.one_apply,e.Ad_one]
    have h0 : x ∈ C.stage 0 := by rw [C.start]; exact Submodule.mem_top
    simpa only [mono,LinearMap.coe_mk,AddHom.coe_mk,Nat.zero_add,pow_one] using atom C h0
  | cons y q ih =>
    simp only [Pi.mul_apply,e.Ad_mul]
    exact turn_box C ih y

end QINilpotent.PaperI.Window
