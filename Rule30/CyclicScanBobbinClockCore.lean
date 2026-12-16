import Rule30.ForwardLoomBobbinDrive

/-! A seven-generation Bobbin orbit containing both deletions and double births in every generation. Each optional ring has 42 high positions and restores the write position. The shorter tip changes it inside the same queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clock42
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

abbrev Step := Fin 7

def phaseAt (i : Step) := ([0,4,2,1,2,3,2] : List Digit)[i.val]!

def tip (i : Step) : Tape :=
  [[4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1],
   [2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1],
   [0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4],
   [2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4],
   [2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0],
   [3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3],
   [1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3]][i.val]!

def ring (i : Step) : Tape :=
  [[4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3],
   [2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1],
   [0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1],
   [2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4],
   [2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4],
   [3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0,3,4,2,4,0],
   [1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4,0,1,3]][i.val]!

def width (i : Step) := [124,123,114,126,126,119,118][i.val]!

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem sendsRing (i : Step) :
    send (phaseAt i) (ring i)=⟨phaseAt i,ring (i+1)⟩ := by decide +revert +kernel

theorem sendsTip (i : Step) :
    send (phaseAt i) (tip i)=⟨phaseAt (i+1),tip (i+1)⟩ := by decide +revert +kernel

theorem measures (i : Step) :
    (ring i).length=42 ∧ (ring i).count 3=10 ∧ (ring i).count 4=10 ∧
    (children (ring i)).length=170 ∧ (children (tip i)).length=width i ∧
      28≤(tip i).length ∧ (tip i).length≤31 := by decide +revert +kernel

def spool (i : Step) : Nat → Tape
  | 0 => tip i
  | n+1 => ring i++spool i n

def wheel (n : Nat) (i : Step) : State := ⟨phaseAt i,spool i n⟩

theorem moves (n : Nat) (i : Step) : turn (wheel n i)=wheel n (i+1) := by
  change send (phaseAt i) (spool i n)=_
  induction n with
  | zero => exact sendsTip i
  | succ n ih =>
    rw [spool,send.append,sendsRing]
    change pre (ring (i+1)) (send (phaseAt i) (spool i n))=_
    rw [ih]
    rfl

theorem sizes (n : Nat) (i : Step) :
    (spool i n).length=42*n+(tip i).length ∧
    (children (spool i n)).length=170*n+width i := by
  induction n with
  | zero => simp only [spool,Nat.mul_zero,Nat.zero_add,(measures i).2.2.2.2.1,and_self]
  | succ n ih =>
    rw [spool,List.length_append,children,List.flatMap_append,List.length_append,←children,←children,
      (measures i).1,(measures i).2.2.2.1]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Clock42
