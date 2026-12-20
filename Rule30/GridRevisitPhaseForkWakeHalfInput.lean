import Rule30.GridRevisitPhaseForkWakeHalfProgram

/-!
The wake receiver can be given any count and either bit. All programs
in this family have the same 269 slots. For a fixed count, changing the
bit changes only the final XOR choice. The 34-clock pulse always has
the same low code, including thirteen cells beyond its nominal width.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)

def request (N : Nat) : Bits := fun i => decide (i=N/270)
def payload (N : Nat) : Bits := fun i => request N i && decide (N%270=0)
def stage (N : Nat) (b : Bool) (n : Nat) := if n<269 then decide (N%270≤n) else b
def operands (N : Nat) (b : Bool) : Bits := fun i => stage N b i ^^ stage N b (i+1)
def machine (y : Row) (N : Nat) (b : Bool) :=
  load y (request N) (payload N) (operands N b) 269

theorem first (N : Nat) : Delay.Latch.First (request N) (N/270) :=
  ⟨decide_eq_true rfl,fun _ l => decide_eq_false (by omega)⟩

theorem independent (N : Nat) (n : Nat) :
    (operands N false n ^^ operands N true n)=decide (n=268) := by
  by_cases e : n=268
  · subst n
    simp [operands,stage]
  by_cases l : n<268
  · rw [operands,operands,stage,stage,stage,stage,
      if_pos (by omega),if_pos (by omega),if_pos (by omega),if_pos (by omega)]
    simp [e]
  rw [operands,operands,stage,stage,stage,stage,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp [e]

theorem running (N : Nat) (b : Bool) (n : Nat) :
    Xor.value (payload N (N/270)) (operands N b) n=stage N b n := by
  induction n with
  | zero => simp [Xor.value,payload,request,stage]
  | succ n ih =>
    rw [Xor.value,ih,operands]
    cases stage N b n <;> cases stage N b (n+1) <;> decide

theorem charged (N : Nat) (b : Bool) (n : Nat) (l : n≤269) :
    Xor.charge (payload N (N/270)) (operands N b) n=min n (N%270) := by
  induction n with
  | zero => simp [Xor.charge]
  | succ n ih =>
    rw [Xor.charge,ih (by omega),running,stage,if_pos (by omega)]
    by_cases e : N%270≤n
    · rw [decide_eq_true e,show (!true).toNat=0 by rfl];omega
    rw [decide_eq_false e,show (!false).toNat=1 by rfl];omega

theorem loaded (N : Nat) (b : Bool) :
    count (N/270) (payload N) (operands N b) 269=N ∧
    data (N/270) (payload N) (operands N b) 269=b := by
  rw [count,charged _ _ _ (by decide),data,running]
  exact ⟨by omega,rfl⟩

theorem common (y : Row) (N : Nat) (b : Bool) :
    Input (frame (machine y N b) (epoch 269)) (source 269-3261) N b := by
  have z := (placed y (request N) (payload N) (operands N b) 269).ready
    (arrive y _ _ (first N) 269)
  rw [(loaded N b).1,(loaded N b).2] at z
  exact z.1

theorem arbitrary (y : Row) (N : Nat) (b : Bool) :
    Full (frame (machine y N b) (epoch 269)) (point 269) (time N) (parity N) b b := by
  have z := (program y (payload N) (operands N b) (first N) 269).1
  rw [(loaded N b).1,(loaded N b).2] at z
  exact z

theorem right (y : Row) (N : Nat) (b : Bool)
    (i : Int) (l : home 0 (N/270+2)≤i) :
    machine y N b i=(record false).testBit ((i-3159).toNat%12226) := by
  rw [machine,east _ _ _ _ _ _ (by unfold source;unfold home at l;omega)]
  apply Xor.right _ _ _ (N/270+1) _ _ l
  intro n h
  simp [payload,request,show n≠N/270 by omega]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
