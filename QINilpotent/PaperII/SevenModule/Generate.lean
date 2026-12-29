module

public import QINilpotent.PaperII.SevenModule.Peak

/-! The six lowering steps generate the seven-dimensional space. The common kernel of the raising operators is just the first line. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



theorem spans : peak.Spans := by
  intro P t h
  change top ∈ P at t
  change ∀ j v, v ∈ P → F j v ∈ P at h
  have p := h false _ t
  have q := h true _ p
  have u := h false _ q
  have r := h false _ u
  have s := h true _ r
  have l := h false _ s
  rintro ⟨a,b,c,d,e,f,g⟩
  have m := P.add_mem (P.add_mem (P.smul_mem a t) (P.smul_mem b p))
    (P.add_mem (P.add_mem (P.smul_mem c q) (P.smul_mem d u))
      (P.add_mem (P.smul_mem (e/2) r) (P.add_mem (P.smul_mem (f/2) s) (P.smul_mem (g/2) l))))
  refine Eq.mp (congrArg (fun x => x ∈ P) ?_) m
  ext <;> simp [top,F]

theorem highest {v : U} (a : E false v = 0) (b : E true v = 0) :
    ∃ t : ℝ, v = t • top := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := v
  simp [E,Prod.ext_iff] at a b
  exact ⟨a₀,by ext <;> simp [top] <;> grind⟩

theorem trivial {v : U} (a : E false v = 0) (b : E true v = 0) (c : F false v = 0) :
    v = 0 := by
  obtain ⟨t,rfl⟩ := highest a b
  have n : t = 0 := by simpa [F,top] using congrArg (fun x : U => x.2.1) c
  rw [n,zero_smul]

end QINilpotent.PaperII.Seven
