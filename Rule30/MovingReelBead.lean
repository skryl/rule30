import Rule30.MovingReelBobbin
import Rule30.CompassGrowthCounterRaceSelect

/-!
A live Bobbin digit that alternates between residues 2 and 1 on
successive sweeps. Two neighboring depth words arrange a phase-two
read of this generated digit at the end of the shorter right operand.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift tree digits escaped decode tags record tail)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select (spin)

def nest (u : Word) : Nat → Word
  | 0 => u
  | j+1 => lift (nest u j)
def lead := nest [true,true,true,false,false,false,false,true,true,true,true]
def cap := nest [true,true,true]
def datum (b : Bool) : Digit := if b then 1 else 2
def part (j : Nat) (b : Bool) :=
  digits (lead j)++([datum b]++digits (cap j))
def sectionAt (i j : Nat) (b : Bool) := State.mk 0 (digits (tree i)++part j b)
def current (i j : Nat) (b : Bool) := sectionAt (i+1) j b

def slot (b : Bool) : Word :=
  if b then [false,false,false,false,true,false]
  else [true,false,false,false,false,false]
def bits (i j : Nat) (b : Bool) :=
  tags (tree (i+1))++(tags (lead j)++(slot b++(tags (cap j)++tail)))
def input (i j : Nat) (b : Bool) := load (bits i j b)

theorem transport (w u : Word) :
    count 1 (tags w++u)=pre (digits w) (count 1 u) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [tags,List.flatMap_cons,←tags,List.append_assoc,count.append]
    have e : (count 1 (record b)).write=1 := by cases b <;> rfl
    rw [e,ih]
    cases b <;> rfl

theorem install (i j : Nat) (b : Bool) :
    turns (scan 0 (input i j b)) 2=current i j b := by
  rw [input,transduction,bits,transport,transport,count.append,
    show (count 1 (slot b)).write=1 by cases b <;> rfl,transport]
  change pre _ (pre _ (pre _ (pre _ ⟨0,[]⟩)))=_
  simp only [pre,List.append_nil,current,sectionAt,part]
  cases b <;> rfl

theorem toggle (j : Nat) (b : Bool) :
    send 0 (part (j+1) b)=⟨0,part j (!b)⟩ := by
  change send 0 (digits (lift (lead j))++([datum b]++digits (lift (cap j))))=_
  rw [send.append,(decode _).1,send.append,
    show (send 0 [datum b]).write=0 by cases b <;> rfl,(decode _).1]
  cases b <;> rfl

def alternate (b : Bool) : Digit := if b then 1 else 0
def diverted (j : Nat) (b : Bool) :=
  escaped (lead j)++([alternate b]++escaped (cap j))

theorem high (j : Nat) (b : Bool) :
    send 4 (part (j+1) b)=⟨4,diverted j b⟩ := by
  change send 4 (digits (lift (lead j))++([datum b]++digits (lift (cap j))))=_
  rw [send.append,(decode _).2,send.append,
    show (send 4 [datum b]).write=4 by cases b <;> rfl,(decode _).2]
  cases b <;> rfl

theorem step (i j : Nat) (b : Bool) :
    turn (sectionAt (i+1) (j+1) b)=sectionAt i j (!b) := by
  change send 0 (digits (lift (tree i))++part (j+1) b)=_
  rw [send.append,(decode _).1,toggle]
  rfl

theorem iter (i j n : Nat) (b : Bool) :
    turns (sectionAt (i+n) (j+n) b) n=sectionAt i j (spin b n) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [turns,show i+(n+1)=i+1+n by omega,show j+(n+1)=j+1+n by omega,
      ih,step,spin]

def queue (i j : Nat) (b : Bool) (n : Nat) :=
  read (input i j b) (stamp (input i j b) (2+n))

theorem reached {i j n : Nat} (a : n≤i) (g : n≤j) (b : Bool) :
    queue i j b n=current (i-n) (j-n) (spin b n) := by
  have z := iter (i-n+1) (j-n) n b
  rw [show i-n+1+n=i+1 by omega,Nat.sub_add_cancel g] at z
  rw [queue,ForwardLoom.Bobbin.Fifo.exact,turns.add,install]
  exact z

end Rule30.MovingReel.Bead
