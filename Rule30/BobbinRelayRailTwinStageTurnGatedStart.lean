import Rule30.BobbinRelayRailTwinStageTurnGatedStream

/-!
An initial bit and a fixed program. The observation line is independent
of both, including the positions of high and low speed transitions.
Each visit before the first underflow exposes the full updated count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

def header (b : Bool) := 2*0x6dede+b.toNat

def input (b : Bool) (f : Program) : Tape :=
  Rec.concat ((header b) <<< 2).testBit 22
    (Repeat.unscan (pulse.take 4) (stock f 0))

theorem bitAt (b : Bool) (f : Program) : input b f 2=b := by
  cases b <;> rfl

theorem placed (b : Bool) (f : Program) :
    Placed (steps (input b f) 4) 22 ⟨0,b⟩ f := by
  have w : Window (input b f) (0+2) (18+2) (header b).testBit := by
    intro i hi
    rw [input,Rec.concat,if_pos (by omega),Nat.testBit_shiftLeft]
    simp [show 2≤0+2+i by omega,show 0+2+i-2=i by omega]
  have r : free 18 (Range.pack (header b) 18)
      ((pulse.take 4).reverse++lead b)=true := by cases b <;> decide +kernel
  obtain ⟨u,v⟩ := Live.split (free_ok (Range.inside w) r)
  have openGate : Primed (steps (input b f) 4) 22 pulse 0 (lead b) := ⟨rfl,u,rfl,v⟩
  refine ⟨by decide,openGate,?_⟩
  change trace (steps (input b f) 4) 22 4=pulse.take 4 at u
  rw [Repeat.before,u,input,Rec.tail,Repeat.packed]

def signal (b : Bool) (f : Program) (j : Nat) : Bool :=
  Rule30.run (row (input b f)) (1354+1365*j) (-625-593*(j:Int))

variable {b : Bool} {f : Program} {j : Nat}

theorem signal_eq (b : Bool) (f : Program) (j : Nat) :
    signal b f j=probe (steps (input b f) 4) 22 j := by
  rw [probe,←steps_add,←run_eq]
  dsimp only [signal,atTime,Cascade.frame]
  rw [Int.zero_add]
  congr 1 <;> omega

theorem physical (l : Legal ⟨0,b⟩ f j) :
    Seen (input b f) (4+1365*j) (22+1958*j) (stateAt ⟨0,b⟩ f j) := by
  obtain ⟨r,m⟩ := (placed b f).read l
  constructor
  · intro k h
    rw [Nat.add_assoc 4,steps_add]
    exact r k h
  rw [Nat.add_assoc 4,Nat.add_assoc 4,steps_add]
  exact m

theorem first (b : Bool) (f : Program) (j : Nat) :
    ((∀k<j, signal b f k=true) ∧ signal b f j=false) ↔
      Legal ⟨0,b⟩ f j ∧ ¬(stateAt ⟨0,b⟩ f j).enabled (f j) := by
  simp only [signal_eq]
  exact (placed b f).firstLow

theorem infinite (b : Bool) (f : Program) :
    (∀j, signal b f j=true) ↔ ∀j, Legal ⟨0,b⟩ f j := by
  simp only [signal_eq]
  exact (placed b f).forever

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
