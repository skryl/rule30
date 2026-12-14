import Rule30.WatchFifteenBit

/-!
Observe the number of remaining blocks at a common time.
The fast case has none. The slower case retains at least
three sevenths of the original count, rounded down. A common
30-tick receiver loads this distinction into the accumulator.
-/
namespace Rule30.Watched.Control.Fifteen

open Store
open Twelve (launchBits)

def leftCount (d : Nat) := 3*d/7
def arrival (d x : Nat) := go (4*d) (pack d x)

variable {d x : Nat}

theorem Word.partial_run (h : Word 7 x) (d : Nat) :
    safe (4*d) (pack d x)=true ∧ ∃ y, arrival d x=pack (leftCount d) y := by
  let u := leftCount d
  have b : 4*d≤turns 7 (d-u) := by
    rw [turns,show mark 7=false by decide,show Bool.toNat false=0 by decide]
    unfold u leftCount;omega
  have a := (h.drain (d-u) 0).2.1
  rw [Nat.zero_add,show turns 7 (d-u)=4*d+(turns 7 (d-u)-4*d) by omega,
    (together _ _ _).1,Bool.and_eq_true] at a
  obtain ⟨f,g⟩ := through a.1 u
  rw [←combine,show u+(d-u)=d by unfold u leftCount;omega] at f g
  exact ⟨f,_,g⟩

theorem Switch.finish (h : Switch x) (l : 2≤d) :
    safe (4*d) (pack d x)=true ∧ Fast (arrival d x) := by
  obtain ⟨n,rfl⟩ : ∃ n,d=n+2 := ⟨d-2,by omega⟩
  obtain ⟨a,b,c⟩ := h.drain n 0
  rw [Nat.zero_add] at a b
  rw [arrival,b,pack]
  exact ⟨a,c⟩

def Receiver (x : Nat) (f : Bool) :=
  if f then Fast x else ∃ y, x=pack 2 y

theorem Word.receiver (h : Word 7 x) (l : 5≤d) : Receiver (arrival d x) false := by
  obtain ⟨y,a⟩ := (h.partial_run d).2
  unfold leftCount at a
  rw [show 3*d/7=2+(3*d/7-2) by omega,combine] at a
  exact ⟨_,a⟩

def receive := [6,1,2,0,0,1,5,3,3]
def output (x : Nat) := feed (plan receive) x >>> 1

theorem receive_time : (plan receive).length=30 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
private theorem reads :
    Short.check 6 13 (fun i => Replay.fits i false) (plan receive) ⟨30,[pack 2 0]⟩=true ∧
    Short.check 6 13 (fun i => Replay.fits i true) (plan receive) ⟨20,[0xc46b0]⟩=true := by
  decide +kernel

theorem Receiver.load {f : Bool} (h : Receiver x f) (cs : List Nat) :
    Held (output x) f ∧
    Gap (launchBits (plan receive++plan cs) x) 30 (input cs (output x)) := by
  have v : Twelve.allowed (plan receive) x=true ∧ Replay.fits (feed (plan receive) x%2^13) f=true := by
    cases f
    · obtain ⟨y,rfl⟩ := h
      have a : pack 2 y%2^30=pack 2 0 := by
        change block (block y)%2^30=block (block 0)
        unfold block;omega
      exact Short.sound (x:=pack 2 y) (p:=⟨30,[pack 2 0]⟩) _ (List.mem_singleton.mpr a) reads.1
    exact Short.sound (x:=x) (p:=⟨20,[0xc46b0]⟩) _ (List.mem_singleton.mpr h) reads.2
  obtain ⟨a,b⟩ := Replay.sound (initial _ _) v.2
  refine ⟨b,?_⟩
  have t := Twelve.execute v.1 (plan cs)
  rw [receive_time] at t
  rw [input,output,low a]
  exact t

def program (d : Nat) (cs : List Nat) := bits (4*d)++(plan receive++plan cs)
def start (d x : Nat) (cs : List Nat) := launchBits (program d cs) (pack d x)

theorem loaded {f : Bool} (a : safe (4*d) (pack d x)=true) (h : Receiver (arrival d x) f)
    (cs : List Nat) :
    Held (output (arrival d x)) f ∧
    Gap (start d x cs) (36*d+30) (input cs (output (arrival d x))) := by
  obtain ⟨b,c⟩ := h.load cs
  have t := Twelve.execute (bits:=bits (4*d)) a (plan receive++plan cs)
  rw [size,show 9*(4*d)=36*d by omega] at t
  exact ⟨b,t.trans c⟩

theorem Word.wait (h : Word 7 x) (l : 5≤d) (cs : List Nat) :
    Held (output (arrival d x)) false ∧
    Gap (start d x cs) (36*d+30) (input cs (output (arrival d x))) :=
  loaded (h.partial_run d).1 (h.receiver l) cs

theorem Switch.wait (h : Switch x) (l : 2≤d) (cs : List Nat) :
    Held (output (arrival d x)) true ∧
    Gap (start d x cs) (36*d+30) (input cs (output (arrival d x))) :=
  loaded (h.finish l).1 (f:=true) (h.finish l).2 cs

end Rule30.Watched.Control.Fifteen
