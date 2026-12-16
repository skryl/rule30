import Rule30.DrumPitchLogicSlot

/-! Common western command stock for both the direct two-bit loop and
the selector. Only a finite program prefix is needed for each cell. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Supply
open DrumMirror.Rail (Held code Tape)
set_option Elab.async false
set_option maxRecDepth 32768

abbrev Script := Nat → List Nat

def tape (p : Script) (j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => p j ++ tape p (j+1) m

def west (p : Script) (j : Nat) : Row := fun i => code (tape p j (-i).toNat) i

def base (p : Script) : Row := fun i =>
  if i<0 then west p 0 i else (entry 0).testBit i.toNat

theorem enough (p : Script) (h : ∀j,0<(p j).length) (j m : Nat) : m≤(tape p j m).length := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tape,List.length_append]
    have := h j
    have next := ih (j+1)
    omega

theorem splitTape (p : Script) (j m k : Nat) :
    tape p j (m+k)=tape p j m++tape p (j+m) k := by
  induction m generalizing j with
  | zero => simp [tape]
  | succ m ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

theorem supplies (p : Script) (h : ∀j,0<(p j).length) (j m : Nat) : Tape (west p j) (tape p j m) := by
  intro i lo hi
  let k := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (tape p j m) (tape p (j+m) k) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (tape p j k) (tape p (j+k) m) i
    (by have z := enough p h j k; unfold k at *; omega) hi
  rw [← splitTape] at a d
  rw [Nat.add_comm k m] at d
  exact d.symm.trans a

theorem prepared (p : Script) (h : ∀j,0<(p j).length) : ∀m,Held (base p) (tape p 0 m) 20 (entry 0) := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supplies p h 0 m i lo hi
  intro i l
  rw [base,if_neg (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Supply
