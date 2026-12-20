import Rule30.LampStopCarrier29Select

/-! First-class physical commands. Composition and blank-west closure depend on the command lengths alone. -/
namespace Rule30.LampStop.Carrier29.Rearm.Select
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def key (k : Nat) : Fin 3 := ⟨min 2 k,by omega⟩

theorem marked {x : Row} {n k : Nat} (a : Arrival x n 0 (29*k)) :
    Shows x n (signal k) := by
  intro j l
  unfold signal carrier at *
  by_cases h : j<29*k
  · rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range]
    exact a.prior _ h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left]
  apply a.active

theorem extract {x : Row} {n k : Nat} (a : Arrival x n 0 (29*k)) :
    Shows x n (raw (key k)) := by
  by_cases l : 2≤k
  · rw [raw,if_pos (show (key k).val=2 by unfold key;simp;omega)]
    intro j h
    simp [carrier] at h ⊢
    simpa only [Nat.zero_add] using a.prior j (by omega)
  have e : (key k).val=k := by unfold key;simp;omega
  rw [raw,e,if_neg (by omega)]
  exact marked a

structure Word where
  size : Nat
  time : Nat
  action : Nat → Nat
  install : Tape → Tape
  run : ∀ {x : Row} {n h : Nat} {s : Tape}, Machine x n h (install s) →
    Machine (frame x time) (n+size) (action h) s

def basic (o : Op) : Word :=
  ⟨o.span,o.ticks,o.act,o.slot,fun h => Machine.step h⟩

def join (u v : Word) : Word where
  size := u.size+v.size
  time := u.time+v.time
  action h := v.action (u.action h)
  install s := u.install (v.install s)
  run h := by
    rw [Ruler.add,←Nat.add_assoc]
    exact v.run (u.run h)

def empty : Word := ⟨0,0,id,id,fun h => by rw [Ruler.origin];exact h⟩
def chain : List Word → Word
  | [] => empty
  | a::u => join a (chain u)

def row (w : List Bool) (u : Word) : Row := fun j =>
  if j≤-↑(port w+u.size:Nat) then false
  else arm w (u.install (fun _ => false)) j

theorem exterior (w : List Bool) (u : Word) :
    (∀j,j≤-↑(port w+u.size:Nat) → row w u j=false) ∧
    ∀j,19≤j → row w u (j+35)=row w u j := by
  refine ⟨fun _ h => if_pos h,?_⟩
  intro j l
  unfold row arm
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),east_period _ _ _ l]

theorem visit (w : List Bool) (u v : Word) :
    Arrival (frame (row w (join u v)) (Fan.base w+u.time)) (port w+u.size) 0
      (29*u.action (w.count true)) := by
  have h := u.run (s:=v.install (fun _ => false)) (arm_read w _)
  rw [Ruler.add]
  apply Meter.same h.live
  apply Ruler.same
  apply Ruler.same
  intro j l
  exact if_neg (by change ¬j≤-↑(port w+(u.size+v.size):Nat);omega)

theorem observe (w : List Bool) (u v : Word) (j : Nat) (l : j≤u.action (w.count true)) :
    frame (row w (join u v)) (Fan.base w+u.time+29*j) (1-↑(port w+u.size:Nat))=
      decide (j=u.action (w.count true)) := by
  rw [Ruler.add]
  exact pulse_first (visit w u v) j l

end Rule30.LampStop.Carrier29.Rearm.Select
