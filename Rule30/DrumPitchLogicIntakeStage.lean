import Rule30.DrumPitchLogicIntakeFold

/-! A stage consumes a standard incoming packet, exposes its two
bits and NAND, and hands a standard packet to any next stage. Stages
may differ in duration. A pickup reads an actual cell of the evolving
row and makes no independence assumption about its value. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Pins (x : Row) (u : Data) := x (-1)=front u ∧ x 2=rear u ∧ x 4=status u

structure Stage where
  blocks : Nat
  positive : 0<blocks
  commands : List Nat
  cost : commands.length=3*blocks
  result : Row → Data → Data
  signals : Row → Data → Prop
  execute : ∀{x ys u},Held x (commands++ys) 20 (entry u) →
    Held (stepBy x blocks) ys 20 (entry (result x u)) ∧ Pins (film x) u ∧ signals x u

namespace Stage

def logic (R : Nat) (h : 2≤R) (f : Update) : Stage where
  blocks := 20*R
  positive := by omega
  commands := slot R f
  cost := slotLength h f
  result := fun _ => f
  signals := fun x u => Signals (film x) R u
  execute := by
    intro x ys u t
    obtain ⟨a,b⟩ := enter (R:=R) (f:=f) t
    have z := runSlot h a
    rw [toRelease,←stepBy_add,show 1+(20*R-1)=20*R by omega] at z
    exact ⟨z.1,⟨(Door.pins a).1,(Door.pins a).2,b⟩,z.2⟩

def nine (c : Radix.Card) : Stage where
  blocks := 54
  positive := by decide
  commands := Radix.slot c
  cost := Radix.cost c
  result := fun _ => Radix.result c
  signals := fun x u =>
    (∀i,0<i → i<54 → Penta.Tern.pin (film x) i=false) ∧
    ∀k,k<9 → Penta.Tern.lamp (film x) (6*k+2)=Radix.output c u k ∧
      Penta.Tern.lamp (film x) (6*k+3)=Radix.flag c u k
  execute := by
    intro x ys u t
    have a := Radix.enter (c:=c) t
    have z := Radix.runSlot a
    rw [toRelease,←stepBy_add] at z
    rw [Radix.slot,List.append_assoc,(gates u).1] at t
    exact ⟨z.1,⟨(Door.pins a).1,(Door.pins a).2,(openGate (u:=u) t).2⟩,z.2⟩

/-- Save any Boolean function in the rear. Read the actual
post-update port into the front without overwriting the rear. -/
def receive (save : Data → Bool) : Stage where
  blocks := 52
  positive := by decide
  commands := slot 2 (fun u => Duplex.mk false (save u))++script
  cost := by rw [List.length_append,slotLength (by decide),duration.2]
  result := fun x u => Duplex.mk (port (stepBy x 40)) (save u)
  signals := fun x u => Signals (film x) 2 u ∧ Dark (film (stepBy x 40))
  execute := by
    intro x ys u t
    rw [List.append_assoc] at t
    have a := (logic 2 (by decide) (fun v => Duplex.mk false (save v))).execute
      (x:=x) (ys:=script++ys) (u:=u) t
    have z := pickup (x:=stepBy x 40) (b:=save u) (ys:=ys) a.1
    rw [←stepBy_add] at z
    exact ⟨z.1,a.2.1,a.2.2,z.2⟩

/-- Concatenation exposes the intermediate physical receipt as well
as all signals of both stages. -/
def append (a b : Stage) : Stage where
  blocks := a.blocks+b.blocks
  positive := by have := a.positive;omega
  commands := a.commands++b.commands
  cost := by rw [List.length_append,a.cost,b.cost,Nat.mul_add]
  result := fun x u => b.result (stepBy x a.blocks) (a.result x u)
  signals := fun x u =>
    a.signals x u ∧ Pins (film (stepBy x a.blocks)) (a.result x u) ∧
    b.signals (stepBy x a.blocks) (a.result x u)
  execute := by
    intro x ys u t
    rw [List.append_assoc] at t
    have first := a.execute t
    have second := b.execute first.1
    rw [←stepBy_add] at second
    exact ⟨second.1,first.2.1,first.2.2,second.2⟩

abbrev Plan := Nat → Stage

def source (p : Plan) : Pair.Source :=
  ⟨fun j => (p j).commands,fun j => by rw [(p j).cost];have := (p j).positive;omega⟩

def offset (p : Plan) : Nat → Nat
  | 0 => 0
  | j+1 => offset p j+(p j).blocks

def value (p : Plan) (x : Row) (u : Data) : Nat → Data
  | 0 => u
  | j+1 => (p j).result (stepBy x (offset p j)) (value p x u j)

def Stored (p : Plan) (j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (Supply.tape (source p).script j m) 20 (entry u)

variable {p : Plan} {j : Nat} {x : Row} {u : Data}

theorem Stored.issue (h : Stored p j x u) :
    Stored p (j+1) (stepBy x (p j).blocks) ((p j).result x u) ∧
    Pins (film x) u ∧ (p j).signals x u := by
  have e (m : Nat) := (p j).execute
    (x:=x) (u:=u) (ys:=Supply.tape (source p).script (j+1) m) (h (m+1))
  exact ⟨fun m => (e m).1,(e 0).2⟩

theorem Stored.atStep (h : Stored p 0 x u) (i : Nat) :
    Stored p i (stepBy x (offset p i)) (value p x u i) := by
  induction i with
  | zero => rw [offset,stepBy_zero,value];exact h
  | succ i ih => rw [offset,stepBy_add,value];exact ih.issue.1

theorem Stored.observe (h : Stored p 0 x u) (i : Nat) :
    let y := stepBy x (offset p i)
    let v := value p x u i
    Pins (film y) v ∧ (p i).signals y v := (h.atStep i).issue.2

theorem Stored.west (h : Stored p j x u) (i : Int) (hi : i<0) :
    x i=Supply.west (source p).script j i :=
  (h (-i).toNat).tape i
    (by have z := Supply.enough _ (source p).positive j (-i).toNat;omega) hi

theorem offset_pos (p : Plan) (start r : Nat) (hr : 0<r) :
    offset p start<offset p (start+r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [←Nat.add_assoc,offset]
    have := (p (start+r)).positive
    by_cases e : r=0
    · subst r;rw [Nat.add_zero];exact Nat.lt_add_of_pos_right (p start).positive
    have := ih (by omega)
    omega

end Stage
end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake
