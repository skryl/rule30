import Rule30.BobbinLogicTailMirrorLaunch

/-! Two different input lengths independently set two expiry dates.
The register grows until the first expiry. An earlier left or right
signal suppresses the other by changing its still encoded digits.
Coincident signals hand the register to the phase-one reader. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
set_option Elab.async false

def lift (d : Digit) : Digit := d+1
def trigger (w : Tape) : Tape := w.flatMap higher ++ [3]
def signalL : Tape := [3,3,3,3]
def signalR : Tape := [2,2,2,2,3,2,3,3,2,2,1,2,2,2,3,2]
def left (n : Nat) := timer (delay n) (trigger signalL)
def right (m : Nat) := timer (delay m) (trigger signalR)
def start (w : Tape) (n m : Nat) := State.mk 4 (w++(left n++right m))
def tape (w : Tape) (n m : Nat) := Energy.literal 4 (start w n m).ones

theorem raised (u : Tape) : send 0 (u.flatMap higher)=⟨0,u.map lift⟩ := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    have e := (show ∀d,send 0 (higher d)=⟨0,[lift d]⟩ by decide +kernel) d
    rw [List.flatMap_cons,List.map_cons,send.append,e]
    exact congrArg (pre [lift d]) ih

theorem primary (u : Tape) : send 4 (trigger u)=⟨0,u⟩ := by
  rw [trigger,send.append,peel]
  change State.mk 0 (u++[])=_
  rw [List.append_nil]

theorem secondary (u : Tape) : send 0 (trigger u)=⟨1,u.map lift⟩ := by
  rw [trigger,send.append,raised]
  change State.mk 1 (u.map lift++[])=_
  rw [List.append_nil]

theorem timers (j k : Nat) (u : Tape) : timer (j+k) u=timer j (timer k u) := by
  induction j with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [Nat.succ_add,timer,ih];rfl

theorem safeTimer (k : Nat) (u : Tape) :
    Over (Safe 4) ((timer (k+1) u).map lift) := by
  intro d h
  obtain ⟨i,g,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,_,t⟩ := List.mem_flatMap.mp g
  exact (show ∀j i,i∈higher j → Safe 4 (lift i) by decide +kernel) j i t

variable {w : Tape} (h : Over West w)
include h

theorem arrive (n : Nat) (v : Tape) (s : State) (g : send 4 v=s) :
    turns ⟨4,w++timer (delay n) v⟩ (3*(n+1))=pre (memory (n+1) w) s := by
  have z : Over (Safe 4) w := fun d e => (show ∀i,West i → Safe 4 i by decide) d (h d e)
  obtain ⟨p,b⟩ := steadyAt z (delay n)
  have k : 3*(n+1)=delay n+1 := by unfold delay;omega
  have m := age (payload h) (n+1)
  rw [k,turns,turn,p,steady b] at m
  rw [k,turns,held z]
  change send 4 (_++v)=_
  rw [send.append,steady b]
  rw [m];exact congrArg (pre _) g

theorem coincide (n : Nat) :
    turns (start w n n) (3*(n+1))=
      ⟨1,memory (n+1) w++(signalL++signalR.map lift)⟩ := by
  rw [start,left,right,←join]
  apply arrive h n _ ⟨1,signalL++signalR.map lift⟩
  rw [send.append,primary]
  exact congrArg (pre _) (secondary signalR)

theorem earlier (n k : Nat) :
    turns (start w n (n+k+1)) (3*(n+1))=
      ⟨0,memory (n+1) w++(signalL++(timer (3*k+2) (trigger signalR)).map lift)⟩ := by
  have e : delay (n+k+1)=delay n+(3*k+2+1) := by unfold delay;omega
  rw [start,left,right,e,timers,←join]
  apply arrive h n _ ⟨0,signalL++(timer (3*k+2) (trigger signalR)).map lift⟩
  rw [send.append,primary]
  exact congrArg (pre _) (raised _)

theorem later (n k : Nat) :
    turns (start w (n+k+1) n) (3*(n+1))=
      ⟨0,memory (n+1) w++(timer (3*k+2) (trigger signalL)++signalR)⟩ := by
  have e : delay (n+k+1)=delay n+(3*k+2+1) := by unfold delay;omega
  rw [start,left,right,e,timers,←join]
  apply arrive h n _ ⟨0,timer (3*k+2) (trigger signalL)++signalR⟩
  rw [send.append,timer,peel]
  exact congrArg (pre _) (primary _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
