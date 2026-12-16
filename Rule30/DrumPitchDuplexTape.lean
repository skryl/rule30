import Rule30.DrumPitchDuplexSlot

/-! One common control field for all four input pairs. Slot zero takes the first physical bit, then any fixed pattern of active and quiet slots may run. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (code Tape)

def mode (p : Policy) (j : Nat) : Mode :=
  if j=0 then 0 else if (p j).1 then 1 else 3
def lane (p : Policy) (j : Nat) := if j=0 then false else (p j).2
def select (p : Policy) (j : Nat) := xor (lane p j) (lane p (j+1))
def slot (p : Policy) (n j : Nat) := script (mode p j) n (p (j+1)).1 (select p j)
def word (p : Policy) (j : Nat) (u : Data) := source (mode p j) (turn (lane p j) u)
def expected (p : Policy) (j : Nat) (u : Data) := active (mode p j) && front (turn (lane p j) u)
def due (n j : Nat) := blocks n*j
def issue (n j k : Nat) := due n j+(5*k+4)

def tape (p : Policy) (n j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => slot p n j++tape p n (j+1) m

def west (p : Policy) (n j : Nat) : Row := fun i => code (tape p n j (-i).toNat) i

def base (p : Policy) (n : Nat) (u : Data) (tail : Row) : Row := fun i =>
  if i<0 then west p n 0 i else if i<20 then (word p 0 u).testBit i.toNat else tail (i-12)

def row (p : Policy) (n : Nat) (u : Data) (tail : Row) := shift (base p n u tail) (-12)

def Fresh (p : Policy) (n j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (tape p n j m) 20 (word p j u)

theorem lookup (p : Policy) (j : Nat) : lit (mode p j)=active (mode p j) := by
  unfold mode
  split
  · rfl
  split <;> rfl

theorem nextWord (p : Policy) (j : Nat) (u : Data) :
    dest (p (j+1)).1 (select p j) (turn (lane p j) u)=word p (j+1) u := by
  rw [dest,select,oriented,word,mode,if_neg (show j+1≠0 by omega)]
  split <;> rfl

theorem enough (p : Policy) (n j m : Nat) : m≤(tape p n j m).length := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tape,List.length_append,slot,total,blocks]
    have := ih (j+1)
    omega

theorem splitTape (p : Policy) (n j m k : Nat) :
    tape p n j (m+k)=tape p n j m++tape p n (j+m) k := by
  induction m generalizing j with
  | zero => simp [tape]
  | succ m ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

theorem supply (p : Policy) (n j m : Nat) : Tape (west p n j) (tape p n j m) := by
  intro i lo hi
  let k := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (tape p n j m) (tape p n (j+m) k) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (tape p n j k) (tape p n (j+k) m) i
    (by have z := enough p n j k;unfold k at *;omega) hi
  rw [← splitTape] at a d
  rw [Nat.add_comm k m] at d
  exact d.symm.trans a

theorem ready (p : Policy) (n : Nat) (u : Data) (tail : Row) :
    Fresh p n 0 (base p n u tail) u := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply p n 0 m i lo hi
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem exterior (p : Policy) (n : Nat) (u : Data) (tail : Row) (i : Int) (l : 8≤i) :
    row p n u tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem changedSites (p : Policy) (n : Nat) (u v : Data) (tail : Row) (i : Int) :
    row p n u tail i≠row p n v tail i ↔
      (i= -1 ∧ front u≠front v) ∨ ((i=5 ∨ i=7) ∧ rear u≠rear v) := by
  have h : ∀u v : Data,∀j : Fin 20,
      (source 0 u).testBit j.val≠(source 0 v).testBit j.val ↔
        (j.val=11 ∧ front u≠front v) ∨ ((j.val=17 ∨ j.val=19) ∧ rear u≠rear v) := by decide +kernel
  rw [row,row,shift,shift,base,base]
  split
  · simp [show i≠-1 by omega,show i≠5 by omega,show i≠7 by omega]
  split
  · rw [show i= -1 ↔ (i- -12).toNat=11 by omega,
      show i=5 ↔ (i- -12).toNat=17 by omega,
      show i=7 ↔ (i- -12).toNat=19 by omega]
    exact h u v ⟨(i- -12).toNat,by omega⟩
  simp [show i≠-1 by omega,show i≠5 by omega,show i≠7 by omega]

end Rule30.DrumPitch.Carry.Duplex
