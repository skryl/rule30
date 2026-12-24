import Rule30.BobbinLogicTailPrimeEpochSwitchScanPeriod

/-! A two-sweep controller. It restores the front record at every
cycle while selecting one of two reversible maps of the entire
remaining word with the newly computed low bit. No period-length
wait is needed to start the next operation. -/

namespace Rule30.WriteChain.Scan.Cycle

set_option maxHeartbeats 4000000

def push (x : Cell) (w : Word) : Word
  | 0 => x
  | i+1 => w i

theorem flowPast (u : Port) (x : Cell) (w : Word) (i : Nat) :
    flow u (push x w) (i+1)=flow (send u x) w i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [flow,ih,push,flow]

theorem across (u : Port) (x : Cell) (w : Word) :
    sweep u (push x w) = push (write u x) (sweep (send u x) w) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [sweep,flowPast,push,push,sweep]

/-- Low piece followed by an unrestricted dependent word. -/
abbrev State := Bool × Word

def record (z : State) := push (false,true) (push (false,z.1) z.2)

def act (b : Bool) (w : Word) := sweep (b,false) (sweep (!b,true) w)

def turn (c : Bool) (z : State) : State :=
  let b := z.1 ^^ c
  (b,act b z.2)

def machine (c : Bool) (z : State) : Nat → State
  | 0 => z
  | t+1 => turn c (machine c z t)

theorem restore (c : Bool) (z : State) :
    evolve (inlet c) (record z) 2=record (turn c z) := by
  obtain ⟨b,w⟩ := z
  rw [evolve,evolve,evolve,record,across,across,across,across]
  cases b <;> cases c <;> rfl

theorem run (c : Bool) (z : State) (t : Nat) :
    evolve (inlet c) (record z) (2*t)=record (machine c z t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ,plus,ih,restore,machine]

theorem reversible (b : Bool) (w : Word) :
    undo (!b,true) (undo (b,false) (act b w))=w := by
  rw [act,backwards,backwards]

theorem preserved (b : Bool) (u v : Word) (n : Nat) :
    Agree n (act b u) (act b v) ↔ Agree n u v := by
  rw [act,act,sweep_exact,sweep_exact]

theorem effect (b : Bool) (w : Word) :
    act b w 0=((w 0).1 ^^ !b,(w 0).2 ^^ !(w 0).1) := by
  have h : ∀ b x y : Bool, write (b,false) (write (!b,true) (x,y)) =
      (x ^^ !b,y ^^ !x) := by decide +kernel
  exact h b _ _

/-- The choice always changes the first selector of the remaining
word, independently of all its contents. -/
theorem distinct (w : Word) : (act false w 0).1 ≠ (act true w 0).1 := by
  rw [effect,effect]
  simp

theorem updated (c : Bool) (z : State) (t : Nat) :
    let old := machine c z t
    let new := machine c z (t+1)
    new.1=(old.1 ^^ c) ∧ new.2=act new.1 old.2 ∧
      (new.2 0).1=((old.2 0).1 ^^ !new.1) ∧
      (new.2 0).2=((old.2 0).2 ^^ !(old.2 0).1) := by
  dsimp only
  rw [machine]
  exact ⟨rfl,rfl,congrArg Prod.fst (effect _ _),congrArg Prod.snd (effect _ _)⟩

/-- The selector written in the first cycle is the condition for
the operand update in the next cycle. -/
theorem nextRead (c : Bool) (z : State) (t : Nat) :
    let old := machine c z t
    let mid := machine c z (t+1)
    let new := machine c z (t+2)
    ((old.2 0).1 ≠ (mid.2 0).1 ↔ mid.1=false) ∧
    ((mid.2 0).2 ≠ (new.2 0).2 ↔ (mid.2 0).1=false) := by
  dsimp only
  rw [(updated c z (t+1)).2.2.2,(updated c z t).2.2.1]
  exact (show ∀x y b : Bool,(x≠(x ^^ !b) ↔ b=false) ∧
    (y≠(y ^^ !(x ^^ !b)) ↔ (x ^^ !b)=false) by decide) _ _ _

def low (z : State) := z.1.toNat+2*(z.2 0).1.toNat

theorem count (z : State) (t : Nat) :
    low (machine true z (t+1))=(low (machine true z t)+1)%4 := by
  rw [low,low,(updated true z t).2.2.1,(updated true z t).1]
  exact (show ∀x y : Bool,(x ^^ true).toNat+2*(y ^^ !(x ^^ true)).toNat=
    (x.toNat+2*y.toNat+1)%4 by decide) _ _

end Rule30.WriteChain.Scan.Cycle
