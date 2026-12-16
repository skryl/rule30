import Rule30.MarchSpoolTap

namespace Rule30.MovingReel.March.Spool
open Drive (Command Program boot finite)
open Fifo (Gates stream slot first pair front script seed)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open QueueVeto.FuseLine (First pulse)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Vault (ear report release stored target Route)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {p : Program} {z : Row} {a b s : Bool} {i n k : Nat} {f : Gates}

/-! The controller prefix never sees a value from the queue.
The final read uses the very same command as each interior read. -/

def steps (n : Nat) := slot n+3

def orders (f : Gates) (n : Nat) (s : Bool) :=
  script f n ++ [first,adapt s,release]

def plan (f : Gates) (n : Nat) (s : Bool) := finite (orders f n s)

def raw (f : Gates) (n : Nat) (s a b : Bool) :=
  boot (plan f n s) (Fifo.seed a b)

theorem size (f : Gates) (n : Nat) (s : Bool) :
    (orders f n s).length=steps n := by simp [orders,Fifo.length,steps]

theorem fits (f : Gates) (n : Nat) (s : Bool) :
    Fifo.Fits (plan f n s) f n := by
  intro j h
  rw [plan,finite,orders,List.getElem?_append_left (by rw [Fifo.length];exact h)]
  exact Fifo.matchesTape f (Nat.le_refl _) j h

theorem earlier (h : k≤n) : Fifo.Fits (plan f n s) f k := by
  intro j l
  exact fits f n s j (by unfold slot at *;omega)

theorem next (f : Gates) (n : Nat) (s : Bool) (i : Nat) :
    plan f n s (slot n+i)=[first,adapt s,release][i]? := by
  rw [plan,finite,orders,List.getElem?_append_right (by rw [Fifo.length];omega),
    Fifo.length,Nat.add_sub_cancel_left]

theorem initial (f : Gates) (n : Nat) (s a b : Bool) :
    Cache.At (plan f n s) (raw f n s a b) 0 24 (Fifo.source a b) :=
  Cache.At.start (Fifo.initial ..) _

theorem opened (f : Gates) (n : Nat) (s a b : Bool) :
    Vault.At (raw f n s a b) (plan f n s) (slot n+1) (bare (stream f a b n)) :=
  openRead (Fifo.runPair (initial ..) (fits f n s)) (next f n s 0)

theorem finish (a0 : Cache.At (plan f n s) z (slot n) 24 (Fifo.pair a b)) :
    Route z (steps n) (a ^^ s) := by
  have r := ship (openRead a0 (next f n s 0)) (next f n s 1) (next f n s 2)
  have h : Vault.At z (plan f n s) (steps n)
      (target (a ^^ s)) := r
  have g : Drive.West (station z (orders f n s).length)
      (Drive.skip (finite (orders f n s)) (orders f n s).length) := by
    rw [size];exact h.1
  refine ⟨?_,?_,?_⟩
  · intro j l
    exact Drive.fixed g j (by rw [size];exact l)
  · simpa only [size] using Drive.exhausted g
  rw [←h.2]
  exact Center.words_equal (fun i _=>by simp [station,view])

theorem route (f : Gates) (n : Nat) (s a b : Bool) :
    Route (raw f n s a b) (steps n) (stream f a b n ^^ s) :=
  finish (Fifo.runPair (initial ..) (fits f n s))

end Rule30.MovingReel.March.Spool
