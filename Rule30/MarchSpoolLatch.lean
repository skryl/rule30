import Rule30.MarchSpoolFit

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

open Fifo (Frame latch)
variable {v : Bool} {r : Nat}

def loop (v : Bool) : Gates := fun _=>latch v
def row (n : Nat) (s v : Bool) := raw (loop v) n s v v

theorem frame (v : Bool) (h : r<n) :
    Frame (plan (loop v) n s) (slot r) (latch v) :=
  (earlier (f:=loop v) (s:=s) (show r+1≤n by omega)).frame

theorem steady (v : Bool) (h : r≤n) : Cache.At (plan (loop v) n s)
    (row n s v) (slot r) 24 (Fifo.pair v v) := by
  induction r with
  | zero =>
    have k := initial (loop v) n s v v
    have g := fits (loop v) n s
    exact Fifo.loadPair k (g 0 (by unfold slot;omega)) (g 1 (by unfold slot;omega))
  | succ r ih =>
    have b := (Fifo.update (frame v (show r<n by omega)) (ih (by omega))).2.2
    rw [show latch v v v=v by cases v <;> rfl] at b
    rw [show slot (r+1)=slot r+5 by unfold slot;omega];exact b

def port (r : Nat) (second : Bool) := if second then slot r+2 else slot r+1

def switched (n : Nat) (s v : Bool) (r : Nat) (second : Bool) :=
  patch (row n s v) (port r second)

theorem fresh (s v : Bool) (h : r<n) (second : Bool) :
    Cache.At (plan (loop v) n s) (switched n s v r second) (slot (r+1)) 24
      (Fifo.pair (if second then !v else v) (!v)) := by
  have u := steady (s:=s) v (show r≤n by omega)
  have g := frame (s:=s) v h
  cases second with
  | false =>
    rw [show slot (r+1)=slot r+1+4 by unfold slot;omega]
    exact lift (Fifo.changeHead u g)
  | true =>
    rw [show slot (r+1)=slot r+2+3 by unfold slot;omega]
    exact lift (Fifo.changeTail u g)

theorem stays (s v : Bool) (g : r+2≤k) (l : k≤n) (second : Bool) :
    Cache.At (plan (loop v) n s) (switched n s v r second) (slot k) 24
      (Fifo.pair (!v) (!v)) := by
  induction g with
  | refl =>
    have h := (Fifo.update (frame v (show r+1<n by omega))
      (fresh s v (show r<n by omega) second)).2.2
    rw [show latch v (if second then !v else v) (!v)=(!v) by
      cases v <;> cases second <;> rfl] at h
    rw [show slot (r+2)=slot (r+1)+5 by unfold slot;omega]
    exact h
  | @step k g ih =>
    have h := (Fifo.update (frame v (show k<n by omega)) (ih (by omega))).2.2
    rw [show latch v (!v) (!v)=(!v) by cases v <;> rfl] at h
    rw [show slot (k+1)=slot k+5 by unfold slot;omega]
    exact h

end Rule30.MovingReel.March.Spool
