import Rule30.DrumPitchLogicIntakeALUCompiler

/-! Issue an arbitrary stream of compiled updates. Every sixth slot
starts a new instruction, every even slot issues a gate and every odd
slot carries its delivery. Both bits and NAND are visible at each
gate. One write at an instruction boundary retains all later code. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def plan (p : Program) : Stage.Plan := fun i => block (p i)
def Ready (p : Program) (j : Nat) := Stage.Stored (plan p) j

def next (p : Program) (j : Nat) (u : Data) : Nat → Data
  | 0 => u
  | n+1 => p (j+n) (next p j u n)

theorem initialValue (p : Program) (u : Data) (n : Nat) : next p 0 u n=Logic.state p u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next,Nat.zero_add,ih,Logic.state]

variable {p : Program} {j : Nat} {x : Row} {u : Data}

theorem Ready.step (h : Ready p j x u) :
    Ready p (j+1) (stepBy x 324) (p j u) := by
  have z := Stage.Stored.issue (p:=plan p) h
  rw [plan,length,result] at z
  exact z.1

theorem Ready.later (h : Ready p j x u) (n : Nat) :
    Ready p (j+n) (stepBy x (324*n)) (next p j u n) := by
  induction n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih => rw [Nat.mul_succ,stepBy_add,next];exact ih.step

theorem Ready.write (h : Ready p j x u) (v : Bool) :
    Penta.Tern.lamp (film x) 50=front u ∧
    Ready p (j+1) (stepBy (Delay.revised x v) 273) (p j (Delay.patch u v)) := by
  have z (m : Nat) := writeBlock (x:=x) (u:=u) (f:=p j)
    (ys:=Supply.tape (Stage.source (plan p)).script (j+1) m) (h (m+1)) v
  exact ⟨(z 0).1,fun m => (z m).2⟩

def middle (f : Update) (u : Data) := move (part f 0) u
def last (f : Update) (u : Data) := move (part f 1) (middle f u)
def Readout (x : Row) (u : Data) := Pins (film x) u ∧ Signals x u

theorem Ready.trace (h : Ready p j x u) :
    Readout x u ∧ Readout (stepBy x 108) (middle (p j) u) ∧
    Readout (stepBy x 216) (last (p j) u) := by
  have z := (Stage.Stored.issue (p:=plan p) h).2
  let b := middle (p j) u
  let d := last (p j) u
  change Pins (film x) u ∧ Signals x u ∧ Pins (film (stepBy x 108)) b ∧
    Signals (stepBy x 108) b ∧ Pins (film (stepBy (stepBy x 108) 108)) d ∧
    Signals (stepBy (stepBy x 108) 108) d at z
  rw [←stepBy_add] at z
  exact ⟨⟨z.1,z.2.1⟩,⟨z.2.2.1,z.2.2.2.1⟩,z.2.2.2.2⟩

variable (p : Program) (a c : Bool) (tail : Row)

def source := Stage.source (plan p)
def row := (source p).row a c tail
def base := (source p).base a c tail
def atSlot (i : Nat) := stepBy (base p a c tail) (120+54*i)
def register (j : Nat) := Logic.state p (mk c a) j

theorem put : EdgeTrain.put (EdgeTrain.put (row p false false tail) 15 a) 54 c=row p a c tail := by
  funext i
  by_cases k : i=54
  · subst i;exact ((source p).inputs a c tail).2.symm
  rw [EdgeTrain.put,if_neg k]
  by_cases l : i=15
  · subst i;exact ((source p).inputs a c tail).1.symm
  rw [EdgeTrain.put,if_neg l]
  exact (source p).only false false tail a c i l k

theorem initial : Ready p 0 (stepBy (base p a c tail) 120) (mk c a) :=
  fun m => ((source p).transfer a c tail m).1

theorem stored (j : Nat) : Ready p j (atSlot p a c tail (6*j)) (register p a c j) := by
  have z := (initial p a c tail).later j
  rw [Nat.zero_add,initialValue,←stepBy_add,show 324*j=54*(6*j) by omega] at z
  exact z

theorem panel (i : Nat) : film (atSlot p a c tail i)=Relay.scene (row p a c tail) i := by
  rw [atSlot,base,place,←Pair.Source.frameAt]
  rfl

def Shows (x : Row) (j : Nat) (u : Data) :=
  Pins (Relay.scene x j) u ∧ Delay.Display (Relay.scene x j) u ∧
    Delay.Display (Relay.scene x (j+1)) (parked u)

theorem shown {i : Nat} (z : Readout (atSlot p a c tail i) u) :
    Shows (row p a c tail) i u := by
  have w : stepBy (atSlot p a c tail i) 54=atSlot p a c tail (i+1) := by
    rw [atSlot,atSlot,←stepBy_add,Nat.mul_succ,Nat.add_assoc]
  rw [Readout,Signals,w,panel,panel] at z
  exact z

theorem display (j : Nat) :
    let r := row p a c tail
    let v := register p a c j
    Shows r (6*j) v ∧ Shows r (6*j+2) (middle (p j) v) ∧ Shows r (6*j+4) (last (p j) v) := by
  have z := (stored p a c tail j).trace
  have t (n : Nat) : stepBy (atSlot p a c tail (6*j)) (54*n)=atSlot p a c tail (6*j+n) := by
    rw [atSlot,atSlot,←stepBy_add,Nat.mul_add 54 (6*j) n,Nat.add_assoc]
  rw [show 108=54*2 by decide,t,show 216=54*4 by decide,t] at z
  exact ⟨shown p a c tail z.1,shown p a c tail z.2.1,shown p a c tail z.2.2⟩

theorem periodic (start n : Nat) (hn : 0<n) (cycle : ∀i,start≤i → p (i+n)=p i) :
    Rotor.Front.Pulse.eventuallyRepeats (row p a c tail) := by
  apply (source p).repeating a c tail 324 start n (by decide) hn
  · intro j l
    change (block (p (j+n))).commands=(block (p j)).commands
    rw [cycle j l]
  intro j _
  have z := Stage.Stored.west (p:=plan p) (stored p a c tail j)
  rw [atSlot,show 54*(6*j)=324*j by omega] at z
  exact z

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
