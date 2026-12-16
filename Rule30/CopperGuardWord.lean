import Rule30.CopperGuardIntervention

/-!
At any site west of a fresh leftmost one, the first six readings
after the leading zeroes always have the form 110a1a. There are
no conditions on the row on the right of the one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard

def Six (z : Nat → Bool) (t : Nat) :=
  z t=true ∧ z (t+1)=true ∧ z (t+2)=false ∧
    z (t+4)=true ∧ z (t+5)=z (t+3)

def Prefix (z : Nat → Bool) (t : Nat) := (∀ i<t, z i=false) ∧ Six z t

def Single (z : Nat → Bool) := ∃ t, Prefix z t

def wave (x : Row) (s : Int) (t k : Nat) := run x t (s-↑t+↑k)

theorem march (x : Row) (s : Int) (t k : Nat) :
    wave x s (t+1) (k+2)=
      localRule (wave x s t k) (wave x s t (k+1)) (wave x s t (k+2)) := by
  unfold wave
  rw [run,step];congr 2 <;> omega

section
variable {x : Row} {s : Int} (l : ∀ i<s, x i=false) (h : x s=true)
include l h

theorem tip (t : Nat) :
    run x t (s-↑t)=true ∧ ∀ i<s-↑t, run x t i=false := by
  induction t with
  | zero => simpa [run] using And.intro h l
  | succ t ih =>
    constructor
    · rw [run,step,ih.2 _ (by omega),ih.2 _ (by omega),
        show s-↑(t+1)+1=s-↑t by omega,ih.1];rfl
    intro i z
    rw [run,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

theorem stripe0 (t : Nat) : wave x s t 0=true := by
  simpa [wave] using (tip l h t).1

theorem stripe1 (t : Nat) : wave x s (t+1) 1=true := by
  obtain ⟨p,b⟩ := tip l h t
  rw [wave,run,step,show s-↑(t+1)+↑(1:Nat)=s-↑t by omega,b _ (by omega),p]
  rfl

theorem stripe2 (t : Nat) : wave x s (t+2) 2=false := by
  rw [march x s (t+1) 0,stripe0 l h,stripe1 l h];rfl

theorem stripe3 (t : Nat) : wave x s (t+3) 3=(!wave x s (t+2) 3) := by
  rw [march x s (t+2) 1,stripe1 l h,stripe2 l h]
  simp [localRule]

theorem stripe4 (t : Nat) : wave x s (t+4) 4=true := by
  rw [march x s (t+3) 2,stripe2 l h,stripe3 l h,
    march x s (t+2) 2,stripe2 l h]
  cases wave x s (t+2) 3 <;> rfl

theorem stripe5 (t : Nat) : wave x s (t+5) 5=wave x s (t+3) 3 := by
  rw [march x s (t+4) 3,stripe4 l h,stripe3 l h (t+1)]
  simp [localRule]

theorem frontWord (t : Nat) : Prefix (fun i => run x i (s-↑t)) t := by
  have e (n : Nat) : run x (t+n) (s-↑t)=wave x s (t+n) n := by
    rw [wave,show s-↑(t+n)+↑n=s-↑t by omega]
  refine ⟨fun i z => (tip l h i).2 _ (by omega), (tip l h t).1, ?_, ?_, ?_, ?_⟩
  · exact (e _).trans (stripe1 l h _)
  · exact (e _).trans (stripe2 l h _)
  · exact (e _).trans (stripe4 l h _)
  exact (e _).trans ((stripe5 l h t).trans (e _).symm)

end

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
