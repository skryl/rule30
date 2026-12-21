import Rule30.BobbinLogicReturnCyclerMerge
import Rule30.BobbinLogicTailPush

/-!
Five active digit classes. Every complete group of 25 equal units
leaves one label 2. Each remainder from zero to four vanishes but
presents its own signal to the control immediately following it.
All five histories begin at the same write phase.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five
open Action (rep)
open Reel (ticks)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 15000000

def unit : Tape := [3,0,3]
def store (n : Nat) := rep unit n
def key (r : Digit) : Digit := 4+2*r
def inverse (i : Digit) : Digit := 3*(i-4)

theorem recover (r : Digit) : inverse (key r)=r := by decide +revert

def base (r : Digit) : Tape :=
  match r.val with
  | 0 => [4,0,1,4,0,4,3,3,4,4,4,1,1,3,4,4,4,1,0,4,4,4,4,4,4,4,4,1,0,1,4,4,4,4,4,4,4,4,4,1,2]
  | 1 => [4,2,4,2,1,1,0,1,0,4,4,1,4,4,4,4,4,1,2,4,4,4,4,4,4,4,4,1,3,1,4,4,4,4,4,4,4,4,3,3,4]
  | 2 => [4,4,1,1,0,1,2,1,3,4,4,1,0,2,4,4,4,1,0,4,4,4,4,4,4,4,4,1,0,1,4,4,4,4,4,4,4,4,4,1,2]
  | 3 => [4,1,2,1,0,4,3,0,4,4,4,1,1,3,4,4,4,1,0,4,4,4,4,4,4,4,4,1,0,1,4,4,4,4,4,4,4,4,4,1,2]
  | _ => [4,3,0,4,3,1,1,1,1,4,4,1,0,0,4,4,4,1,3,4,4,4,4,4,4,4,4,1,1,1,4,4,4,4,4,4,4,4,3,3,2]

def reply (r : Digit) : Tape :=
  match r.val with
  | 0 => [4,0,1,4,0,4,3,3,4,4,4,1,1,3,4,4,4,1,0,4,4,4,4,4,4,4,4,1,0,1,4,4,4,4,4,4,4,4,4,1,2]
  | 1 => [1,2,4,2,1,1,0,1,1,4,4,1,4,4,4,4,4,1,2,4,4,4,4,4,4,4,4,1,3,1,4,4,4,4,4,4,4,4,3,3,4]
  | 2 => [3,4,1,2,0,3,3,3,3,4,4,1,0,2,4,4,4,1,0,4,4,4,4,4,4,4,4,1,0,1,4,4,4,4,4,4,4,4,4,1,2]
  | 3 => [0,1,3,2,1,1,0,1,0,4,4,1,4,4,4,4,4,1,2,4,4,4,4,4,4,4,4,1,3,1,4,4,4,4,4,4,4,4,4,1,3]
  | _ => [2,3,1,1,0,1,2,1,3,4,4,1,0,2,4,4,4,1,0,4,4,4,4,4,4,4,4,1,0,1,4,4,4,4,4,4,4,4,3,3,3]

theorem group (r : Digit) : Sends (base r) (store 25) (base r) [2] := by
  apply Reel.sound
  decide +revert +kernel

theorem remainder (r : Digit) : Sends (base r) (store r.val) (reply r) [] := by
  apply Reel.sound
  decide +revert +kernel

theorem headers (r : Digit) :
    (base r).length=41 ∧ (reply r).length=41 ∧
    base r=4 :: (key r + 1) :: (base r).drop 2 ∧
    reply r=key r :: (reply r).tail := by decide +revert +kernel

theorem split (r : Digit) (x : Nat) :
    Sends (base r) (store (25*x+r.val)) (reply r) (ticks 2 x) := by
  have g : Sends (base r) (store (25*x)) (base r) (ticks 2 x) := by
    rw [store,Action.rep.mul]
    exact Scale.copies (group r) x
  rw [store,Action.rep.add]
  have s := g.join (remainder r)
  rw [List.append_nil] at s
  exact s

def renew : Tape := [3,3,4,3,3]

theorem returnUnit : Sends renew [2] renew unit := by
  apply Reel.sound
  decide +kernel

def factor : Nat → Tape
  | 0 => Calls.Tail.jump ++ [2,0]
  | 1 => []
  | j+2 => if j+2=625 then Calls.Tail.shifts 4 else [4] ++ Merge.route j ++ [2]

theorem scalar (a : Nat) : Sends (factor a) [2] (factor a) (ticks 2 a) := by
  match a with
  | 0 => exact Calls.Tail.five.thenRun (show Sends [2,0] (ticks 2 5) [2,0] [] from ⟨rfl,rfl⟩)
  | 1 => exact ⟨rfl,rfl⟩
  | j+2 =>
    rw [factor]
    by_cases h : j+2=625
    · rw [if_pos h,h]
      exact Calls.Tail.scaled 4
    rw [if_neg h]
    have e : Sends [4] [2] [4] [0] := ⟨rfl,rfl⟩
    have f : Sends [2] [0] [2] [2] := ⟨rfl,rfl⟩
    exact (e.thenRun (Merge.scale j)).thenRun (Reel.copies f _)

def more (a : Nat) := factor a ++ renew
def input (r : Digit) (a : Nat) := base r ++ more a
def signal (r : Digit) (a : Nat) := reply r ++ more a
def exit (r : Digit) (a : Nat) := (input r a).tail ++ [4]
def cost (a : Nat) := 41+(more a).length

theorem arithmetic (r : Digit) (a x : Nat) :
    Sends (input r a) (store (25*x+r.val)) (signal r a) (store (a*x)) := by
  have g : Sends (factor a) (ticks 2 x) (factor a) (ticks 2 (a*x)) := by
    rw [ticks,ticks,Action.rep.mul]
    exact Scale.copies (scalar a) x
  exact (split r x).thenRun (g.thenRun (Scale.copies returnUnit _))

theorem ports (r : Digit) (a : Nat) :
    (input r a).length=cost a ∧ (signal r a).length=cost a ∧
    (exit r a).length=cost a ∧ 4::exit r a=input r a++[4] ∧
    signal r a=key r :: (signal r a).tail ∧
    exit r a=(key r + 1) :: (exit r a).tail := by
  obtain ⟨s,t,l,g⟩ := headers r
  have x : (input r a).length=cost a := by rw [input,List.length_append,s];rfl
  refine ⟨x,by rw [signal,List.length_append,t];rfl,?_,?_,?_,?_⟩
  · rw [exit,List.length_append,List.length_tail,x]
    unfold cost
    simp only [List.length_cons,List.length_nil]; omega
  · rw [exit,input,l]; rfl
  · rw [signal,g]; rfl
  · rw [exit,input,l]; rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five
