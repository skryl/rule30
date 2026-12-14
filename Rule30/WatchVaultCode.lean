import Rule30.WatchVaultData

/-!
A command chooses the number of waiting cycles and an input bit.
The same rail carries every assignment of the stored bit.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

structure Cmd where
  delay : Nat
  arg : Bool
  deriving Repr, DecidableEq

def Slot.after (s : Slot) : Nat → Slot
  | 0 => s
  | d+1 => s.waited.after d

def Cmd.get (c : Cmd) (s : Slot) := (s.after c.delay).load c.arg
def Cmd.next (c : Cmd) (s : Slot) := (c.get s).save
def Cmd.waiting (c : Cmd) := turns (8*c.delay)
def Cmd.increments (c : Cmd) := 8*c.delay + if c.arg then 0 else 2
def Cmd.code (c : Cmd) := c.waiting ++ (readCode c.arg ++ stroke)
def Cmd.first (c : Cmd) := c.waiting ++ select c.arg
def Cmd.second (c : Cmd) := c.first ++ carry
def Cmd.ticks (c : Cmd) := 30*c.increments+748
def Cmd.span (c : Cmd) := 12*c.increments+264

def program (cs : List Cmd) : Program := cs.flatMap Cmd.code
def compute : List Cmd → Slot → Slot
  | [],s => s
  | c::cs,s => compute cs (c.next s)

def duration (cs : List Cmd) := time (program cs)
def travel (cs : List Cmd) := width (program cs)

theorem Slot.after_bit (s : Slot) (d : Nat) : (s.after d).bit=s.bit := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [after,ih,waited_bit]

theorem Cmd.get_bit (c : Cmd) (s : Slot) : (c.get s).bit=(s.bit && c.arg) := by
  rw [get,Slot.load_bit,Slot.after_bit]

theorem Cmd.next_bit (c : Cmd) (s : Slot) : (c.next s).bit=(!(s.bit && c.arg)) := by
  rw [next,get,Slot.save_bit,Slot.after_bit]

theorem append (cs ds : List Cmd) :
    program (cs++ds)=program cs++program ds ∧
    travel (cs++ds)=travel cs+travel ds ∧ duration (cs++ds)=duration cs+duration ds := by
  have p : program (cs++ds)=program cs++program ds := List.flatMap_append
  unfold travel duration
  rw [p]
  exact ⟨rfl,plus _ _⟩

theorem Cmd.entry (c : Cmd) : c.first=turns c.increments ++ stage 44 15370989546879 0 0 6 := by
  rw [first,waiting,select,mask,increments,turns_add,List.append_assoc]

theorem Cmd.layout (c : Cmd) :
    c.code=c.first++(carry++stroke) ∧ c.code=c.second++stroke := by
  simp [code,readCode,first,second,List.append_assoc]

theorem Cmd.parts (c : Cmd) :
    width c.first=12*c.increments+72 ∧ time c.first=30*c.increments+224 ∧
    width c.second=12*c.increments+132 ∧ time c.second=30*c.increments+374 := by
  have a : width (stage 44 15370989546879 0 0 6)=72 ∧
      time (stage 44 15370989546879 0 0 6)=224 := by decide +kernel
  have e := turns_size c.increments
  have f := turns_size 5
  rw [second,entry,carry]
  simp only [(plus _ _).1,(plus _ _).2,a.1,a.2,e.1,e.2,f.1,f.2]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem Cmd.size (c : Cmd) : width c.code=c.span ∧ time c.code=c.ticks := by
  have a : width stroke=132 ∧ time stroke=374 := by decide +kernel
  rw [c.layout.2,(plus _ _).1,(plus _ _).2,a.1,a.2,c.parts.2.2.1,c.parts.2.2.2]
  unfold span ticks
  omega

theorem sizes (c : Cmd) (cs : List Cmd) :
    travel (c::cs)=c.span+travel cs ∧ duration (c::cs)=c.ticks+duration cs := by
  unfold travel duration
  rw [show program (c::cs)=c.code++program cs by simp [program],
    (plus _ _).1,(plus _ _).2,c.size.1,c.size.2]
  exact ⟨rfl,rfl⟩

theorem bounded (cs : List Cmd) :
    travel cs≤duration cs ∧ duration cs%2=0 ∧ (cs≠[] → 0<travel cs) := by
  induction cs with
  | nil => exact ⟨Nat.le_refl _,rfl,fun e => False.elim (e rfl)⟩
  | cons c cs ih =>
    rw [(sizes c cs).1,(sizes c cs).2,Cmd.ticks,Cmd.span]
    omega

end Rule30.Watched.Control.Motion.Vault
