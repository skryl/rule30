import Rule30.QuickLibraryBraidPulse

/-!
A spatial period of nine gives a temporal period of 72 on rays moving
one cell to the right at each tick. The trace on any one of those rays
determines the full periodic diagram by a phase shift.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

def trace (k : Nat) : Bool := (0x5ae8a698d594b554af : Nat).testBit (k%72)

def phase (t : Nat) (i : Int) : Nat := ((↑t+56*i)%72).toNat

def field (t : Nat) (i : Int) : Bool := trace (phase t i)

def plate : Row := field 0

theorem phase_lt (t : Nat) (i : Int) : phase t i<72 := by unfold phase; omega

theorem phase_add (t s : Nat) (i : Int) : phase (t+s) i=(phase t i+s)%72 := by
  unfold phase; omega

theorem phase_step (t : Nat) (i : Int) : phase t (i+1)=(phase t i+56)%72 := by
  unfold phase; omega

theorem trace_mod (k : Nat) : trace (k%72)=trace k := by simp [trace]

theorem literal (i : Int) : plate i=(0x181 : Nat).testBit (i%9).toNat := by
  have h (k : Fin 9) : trace (56*k.val)=(0x181 : Nat).testBit k.val := by
    decide +revert +kernel
  rw [plate,field,show phase 0 i=(56*(i%9).toNat)%72 by unfold phase; omega,trace_mod]
  exact h ⟨(i%9).toNat,by omega⟩

theorem nine (i : Int) : plate (i+9)=plate i := by
  rw [literal,literal,show (i+9)%9=i%9 by omega]

theorem tick (t : Nat) (i : Int) : field (t+1) i=
    (field t i ^^ (field t (i+1) || field t (i+2))) := by
  have h (k : Fin 72) : trace (k.val+1)=
      (trace k.val ^^ (trace (k.val+56) || trace (k.val+112))) := by
    decide +revert +kernel
  unfold field
  rw [phase_add,phase_step,show phase t (i+2)=(phase t i+112)%72 by unfold phase; omega,
    trace_mod,trace_mod,trace_mod]
  exact h ⟨_,phase_lt _ _⟩

theorem diagram (t : Nat) : moving plate t=field t := by
  induction t with
  | zero => rw [moving_zero]; rfl
  | succ t ih => funext i; rw [moving_step,ih,tick]

theorem period (k t : Nat) : field (72*k+t)=field t := by
  funext i
  rw [field,field,show phase (72*k+t) i=phase t i by unfold phase; omega]

theorem later (t s : Nat) (i : Int) : field (t+s) i=trace (phase t i+s) := by
  rw [field,phase_add,trace_mod]

theorem previous (t s : Nat) (i : Int) : field (t+s) (i-1)=trace (phase t i+s+16) := by
  rw [field,show phase (t+s) (i-1)=(phase t i+s+16)%72 by unfold phase; omega,trace_mod]

theorem following (t s : Nat) (i : Int) : field (t+s) (i+1)=trace (phase t i+s+56) := by
  rw [field,show phase (t+s) (i+1)=(phase t i+s+56)%72 by unfold phase; omega,trace_mod]

theorem align (i : Int) : ∃ t<72, phase t i=0 := by
  refine ⟨(72-phase 0 i)%72,by omega,?_⟩
  unfold phase; omega

end Rule30.Quick.Seven.Library.Seal
