import Rule30.TwoRenewPipelineJob

/-!
All eight independent choices of a next sign on a negative wrap,
an exact zero, or a positive result take two 13-tick turns.
Changing to the complementary policy toggles one command bit.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode debt)
open Feedback.Five Feedback Recurrent Control Packet Routing.Op
set_option Elab.async false

abbrev Policy := Fin 8

def choose (k : Policy) (underflow zero : Bool) :=
  k.val.testBit (if underflow then 0 else if zero then 1 else 2)

def follow (k : Policy) (v : View) := choose k (v.post 2) v.zero

def route (k : Policy) : Nat := [6787,42209,291768,331580,331068,291736,304353,6819][k.val]!

private def reply (k : Policy) (s : State) : State :=
  [[2,2,2,2,2],
   [1,1,2,2,2],
   [2,2,1,2,1],
   [1,1,1,2,1],
   [2,2,2,1,2],
   [1,1,2,1,2],
   [2,2,1,1,1],
   [1,1,1,1,1]][k.val]![s.val]!

private def plans (k : Policy) (s : State) : Dense.Steps :=
  [[(9,"33133"),(12,"31333")],
   [(9,"13333"),(12,"31333")],
   [(10,"33331"),(12,"13333")],
   [(10,"13333"),(10,"13333")],
   [(9,"31333"),(10,"13333")],
   [(8,"33133"),(10,"13333")],
   [(8,"13333"),(10,"13333")],
   [(9,"13333"),(9,"13333")],
   [(10,"13333"),(12,"13333")],
   [(9,"31333"),(10,"33133")],
   [(8,"13333"),(10,"31333")],
   [(10,"13333"),(10,"33133")],
   [(11,"13333"),(12,"13333")],
   [(10,"13333"),(10,"13333")],
   [(9,"31333"),(10,"33313")],
   [(8,"13333"),(10,"33313")],
   [(9,"13333"),(11,"31333")],
   [(11,"13333"),(11,"31333")],
   [(10,"13333"),(13,"31333")],
   [(11,"31333"),(11,"13333")],
   [(9,"13333"),(9,"31333")],
   [(9,"13333"),(9,"31333")],
   [(11,"13333"),(12,"13333")],
   [(10,"13333"),(11,"13333")],
   [(11,"31333"),(12,"31333")],
   [(8,"13333"),(10,"13333")],
   [(10,"13333"),(10,"33133")],
   [(11,"13333"),(10,"13333")],
   [(10,"13333"),(10,"13333")],
   [(9,"31333"),(10,"13333")],
   [(9,"13333"),(9,"13333")],
   [(9,"33313"),(9,"13333")],
   [(11,"13333"),(11,"31333")],
   [(10,"13333"),(10,"33313")],
   [(11,"31333"),(12,"13333")],
   [(9,"33133"),(13,"31333")],
   [(9,"13333"),(13,"31333")],
   [(10,"33331"),(13,"13333")],
   [(10,"13333"),(9,"13333")],
   [(9,"31333"),(9,"13333")]][5*k.val+s.val]!

private theorem route_safe (k : Policy) : [route k,140453].all Dense.safe=true := by
  decide +revert +kernel

set_option maxHeartbeats 10000000 in
private theorem checked (k : Policy) (s : State) :
    Five.check (reply k s) [route k,140453] (plans k s) 8 (packet s)=true := by
  decide +revert +kernel

def bridge (k : Policy) : Device where
  tape := [route k,140453]
  action := reply k
  safe := route_safe k
  run := by
    intro x y s h
    exact Five.run_all (route_safe k) h.base h.data (checked k s)

theorem bridge_action (k : Policy) (m : Mode) :
    (bridge k).action (label m)=sign (choose k (debt m) (debt m || spill m)) := by
  cases m <;> decide +revert +kernel

def rev (k : Policy) : Policy := 7-k

theorem reverse (k : Policy) (a b : Bool) :
    choose (rev k) a b=(!choose k a b) := by decide +revert +kernel

theorem one_bit (k : Policy) :
    route (rev k)=route k ^^^ (1 <<< [5,18,5,9,9,5,18,5][k.val]!) := by decide +revert +kernel

theorem View.Live.relay {k : Policy} {v : View} {m : Mode} {y : Row}
    (h : v.Live (Dense.load (bridge k).tape y) m) :
    Held (frame v.post 2) y (sign (follow k v)) := by
  have b := (bridge k).run h.complete
  rw [bridge_action] at b
  rw [follow,h.underflow,h.signal]
  exact b

theorem View.Live.standard {v : View} {m : Mode} {y : Row} (h : v.Live y m) :
    follow 3 v=v.zero := by
  rw [follow,h.underflow,h.signal]
  cases m <;> rfl

end Rule30.Two.Renewal.Pipeline
