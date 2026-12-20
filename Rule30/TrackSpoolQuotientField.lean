import Rule30.LampStopOctaveAlarm
import Rule30.GridRevisitPhaseWheelFixed

/-!
An eight-state computation can hand its actual result bit to an
infinite westward train. The train needs neither a second copy of
the program nor a new launch. The same two periodic exteriors work
for all command lists, all initial register values and all times.
-/
namespace Rule30.TrackSpool.Quotient.Field
open LampStop.Octave
open Grid.Revisit.PhaseCounter hiding idle
open Grid.Revisit.PhaseCounter.Wheel.Hold (idle Held)
open HiddenFollow.Phase (body)
open HiddenFollow.Phase.Tap (background periodic)
open Ruler (frame)

def age (n : Nat) := 3552*n+897
def span (n : Nat) := 4776*n+1194
def exit (n : Nat) : Int := -(1224*↑n+297)
def feed (n : Nat) :=
  placePart .probe (-(1224*↑n)) (idle (exit n) 30)
def board (q : Fin 8) (v : List Op) := launch (tape 0 v (feed v.length)) 0 q

def mark (b : Bool) : Fin 4 := if b then 1 else 0
def bit (q : Fin 8) (v : List Op) := decide (execute v q=1)

theorem handoff {x : Row} {q : Fin 8} {v : List Op}
    (a : Edge x 0 .a q) (b : ∀r,r<0 → x r=tape 0 v (feed v.length) r) :
    Held (run x (age v.length)) (exit v.length) (mark (bit q v)) := by
  obtain ⟨s,t⟩ := flow a b
  rw [Int.zero_sub] at s t
  obtain ⟨u,w⟩ := pass (a:=.probe) s t
  have p := (by decide +kernel : ∀i,
      Lane.b.state (Part.probe.send i)=Wheel.Lane.a.state (mark (decide (i=1))) ∧
      Lane.b.offset (Part.probe.send i)=Wheel.Lane.a.offset (mark (decide (i=1)))) (execute v q)
  rw [←run_add,show Part.probe.port (-(1224*↑v.length))=exit v.length by
    unfold Part.port exit;rw [show Part.probe.cost=897 by rfl];omega] at u w
  rw [Edge,show Part.probe.dst=Lane.b by rfl,p.1,p.2] at u
  exact ⟨u,w⟩

theorem begin (q : Fin 8) (v : List Op) :
    Held (run (board q v) (age v.length)) (exit v.length) (mark (bit q v)) := by
  obtain ⟨a,b⟩ := starts (tape 0 v (feed v.length)) 0 q
  exact handoff a b

theorem train (q : Fin 8) (v : List Op) (k : Nat) :
    Held (run (board q v) (age v.length+1776*k))
      (exit v.length-612*↑k) (mark (bit q v)) := by
  rw [run_add]
  exact Wheel.Hold.stored (begin q v) k

theorem aligned (n : Nat) (r : Int) (l : r< -(span n:Int)) :
    idle (exit n) 30 (r+↑(age n))=idle 0 (4+age n) r := by
  unfold age exit
  unfold span at l
  rw [idle,idle,if_pos (by omega),if_pos (by omega),background,background,body,body]
  let k := (-(1224*(n:Int)+297)-1-(r+↑(3552*n+897:Nat))).toNat
  have u : ((0:Int)-1-r).toNat=k+4776*n+1194 := by unfold k;omega
  rw [u,show (k+4776*n+1194)/1194=k/1194+4*n+1 by omega,
    show 4+(3552*n+897)+13*(k/1194+4*n+1)=(30+13*(k/1194))+34*(106*n+26) by omega,
    Nat.add_mul_mod_self_left,show (k+4776*n+1194)%1194=k%1194 by omega]

def extent (n : Nat) := 199*(24*n+6+age n)

theorem common (q : Fin 8) (v : List Op) (r : Int) (l : r< -(extent v.length:Int)) :
    board q v r=idle 0 4 r := by
  have a (s : Int) (u : s< -199*↑(24*v.length+6:Nat)) :
      frame (board q v) (age v.length) s=idle 0 (4+age v.length) s := by
    rw [frame,(begin q v).2 _ (by unfold age exit;omega),aligned _ _ (by unfold span;omega)]
  exact Wheel.Hold.undoAll a _ (by unfold extent at l;omega)

theorem outside (q : Fin 8) (v : List Op) :
    (∀r,r< -(extent v.length:Int) → board q v (r-40596)=board q v r) ∧
    (∀r,305≤r → board q v r=false) := by
  refine ⟨?_,fun r h => silent _ _ _ _ (by omega)⟩
  intro r l
  rw [common _ _ _ (by omega),common _ _ _ l,idle,idle,if_pos (by omega),
    if_pos (by omega),show ((0:Int)-1-(r-40596)).toNat=((0:Int)-1-r).toNat+40596 by omega,periodic]

end Rule30.TrackSpool.Quotient.Field
