import Rule30.ForwardLoomBobbinSwitch

/-! The two histories produced by an arbitrary row of crossed pairs.
A single bank pair supplies any two continuations for the entire row. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open HiddenTile.Ivy.Fifo (Word)
open Switch (Passive Holds)
set_option Elab.async false

def trail (a : Bool) : Tape := if a then [0,1,2,3] else [2,2,2,2]
def path (a : Bool) : Tape := [1,0,0]++trail a
def arriving (a : Bool) : Tape := [0,0,0]++trail a
def cursor (a : Bool) : Digit := if a then 3 else 2

def packet : Bool → Bool → Tape
  | false,true =>
    [1,0,0,2,0,0,0,2,2,2,2,0,0,0,0,2,1,0,1,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,0,0,0,2,2,
     0,0,0,2,2,2,0,0,0,2,0,0,0,0,2,2,0,0,0,1,1,1,1]
  | false,false =>
    [2,2,2,2,1,1,1,0,2,1,1,0,0,0,0,1,0,0,0,0,2,1,0,1,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,
     0,0,0,2,2,0,0,0,2,2,0,0,0,2,0,0,0,0,2,2,0,0,0,1,1,1,1]
  | true,true =>
    [1,0,2,2,2,2,0,0,1,1,1,0,2,2,2,1,0,2,2,0,1,0,2,2,2,0,0,1,1,1,0,2,2,2,0,0,2,2,2,1,
     1,0,0,2,1,0,1,1,0,0,0,0,2,2,1,0,1,0,0,0,0,2,2,0,0,0,1,1,1,1]
  | true,false =>
    [1,0,1,1,1,0,2,2,0,1,1,1,0,1,1,0,2,2,2,1,1,0,0,1,1,1,0,2,2,0,1,1,1,0,2,1,1,0,0,1,
     0,0,0,1,0,0,0,2,2,0,0,0,2,2,0,0,0,2,0,0,0,0,2,2,0,0,0,1,1,1,1]

theorem limits (a b : Bool) :
    Passive (packet a b) ∧ (packet a b).length≤71 := by
  have h : ∀x y, (packet x y).all (fun r => decide (r.val<3))=true ∧
      (packet x y).length≤71 := by decide +kernel
  obtain ⟨l,r⟩ := h a b
  simp only [List.all_eq_true,decide_eq_true_eq] at l
  exact ⟨l,r⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
theorem packetAt (a b x : Bool) :
    Holds (path a) (packet b x) (if a=b then middle [x] else []) := by
  apply Scale.pass.sound
  decide +revert +kernel

def decoder : Switch.Decoder := ⟨path,cursor,packet,71,limits,packetAt⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
