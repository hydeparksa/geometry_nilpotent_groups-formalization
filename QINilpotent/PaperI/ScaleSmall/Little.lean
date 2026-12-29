module

public import QINilpotent.PaperI.ScaleSmall.Balls

/-! Uniform sublinearity of continuous centred Hilbert cocycles on nilpotent groups, by cutting once. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {f : G → E} {B : Set G}
variable [TopologicalSpace G] [SecondCountableTopology G] [Group.IsNilpotent G]
    (strong : S.Strong) (h : Additive S f) (hc : Continuous f)
    (red : ∀ g, f g ∈ (Space.fixed S ⊤).Wᗮ)

namespace Additive
include strong h

theorem primitives :
    ∃ (P : ℕ → Space S), (∀ x ∈ (Space.fixed S ⊤).Wᗮ,
      Tendsto (fun j => (P j).P x) atTop (𝓝 x)) ∧
      ∀ j, ∃ p, ∀ g, (P j).P (f g) = S.T g p - p := by
  obtain ⟨P,_,ht,hp⟩ := common_cocycles S strong
  refine ⟨P,fun x hx => ?_,fun j => ?_⟩
  · simpa only [(Space.fixed S ⊤).kill hx,sub_zero] using ht x
  · let ρ : G →* Module.End ℝ ℝ := 1
    let d := fun g => LinearMap.toSpanSingleton ℝ E (f g)
    have hu : Twist.Unipotent ρ := fun g => by
      change IsNilpotent ((1 : Module.End ℝ ℝ) - 1)
      rw [sub_self]
      exact ⟨1,pow_one _⟩
    have ha : Twist.Cocycle S ρ d := by
      intro g k
      apply LinearMap.ext
      intro t
      change t • f (g*k) = t • f g + S.T g (t • f k)
      rw [h,smul_add,map_smul]
    obtain ⟨p,⟨_,he⟩,_⟩ := hp j ℝ ρ hu d ha
    refine ⟨p 1,fun g => ?_⟩
    have eq := he g 1
    change S.T g (p 1) - p 1 = (P j).P ((1:ℝ) • f g) at eq
    rwa [one_smul,eq_comm] at eq

include hc red in
theorem little (hB : IsCompact B) : Small B (fun g => ‖f g‖) := by
  obtain ⟨P,ht,hp⟩ := h.primitives strong
  apply small_of_affine
  intro ε he
  obtain ⟨j,hj⟩ := (uniform (P := P) (hB.image hc)
    (fun _ hx => by obtain ⟨g,_,rfl⟩ := hx; exact ht _ (red g)) he).exists
  obtain ⟨p,ep⟩ := hp j
  refine ⟨‖p‖ + ‖p‖,fun n g hg => ?_⟩
  have hh := h.remainder (P j).perp (fun k hk => hj _ (mem_image_of_mem _ hk)) n g hg
  have h₁ : ‖(P j).P (f g)‖ ≤ ‖p‖ + ‖p‖ := by
    rw [ep,← S.norm g p]
    exact (norm_sub_le _ _).trans (by rw [S.norm])
  have eq : f g = (P j).P (f g) + (P j).perp.P (f g) := by
    rw [Space.proj_perp,add_sub_cancel]
  exact (congrArg norm eq).le.trans ((norm_add_le _ _).trans (add_le_add h₁ hh))

end Additive

end QINilpotent.PaperI.Scaling
