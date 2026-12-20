import Rule30.GridRevisitVisitQuadPulseBeatMeetResult
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeLaunch

/-!
The issued marker controls a fresh unbounded count. For every turn the entire train is specified, including its final marker, and a physical bit reports whether growth is enabled.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Twin.Stage

def Signal (x : Row) (r : Nat) (z : Bool) :=
  2≤r ∧ Shows x r (Field.register (!z)) ∧ drop (western x) r=Wake.stock

def Growing (x : Row) (r : Nat) (z : Bool) (i : Nat) :=
  Train (frame x (96*i)) (r+152*i) (if z then i else 0) (!z) ∧
  drop (western (frame x (96*i))) (r+152*i)=Wake.stock

variable {x : Row} {r w : Nat} {a b z : Bool}

theorem Signal.forever (q : Signal x r z) (i : Nat) : Growing x r z i := by
  let n := 100+300*i
  have v := view x n
  have e : (Field.register (!z)).length≤12 := by cases z <;> decide
  have u := (v.history q.1 (u:=Field.register (!z)) (by unfold n;omega)).mpr q.2.1
  have p : Running (crop x n) (n+r) 0 (!z) := ⟨rfl,⟨u⟩⟩
  have g := (v.tail (w:=r) (by omega)).trans q.2.2
  obtain ⟨m,l⟩ := Wake.pump (by omega) p g i
  rw [Nat.add_assoc] at m l
  have f := v.advance (96*i)
  refine ⟨?_,?_⟩
  · apply (f.history (by have := q.1;omega) _).mp
    · apply m.pulses.future.join
      rw [List.length_reverse,stack,train_size];exact m.mark.future
    rw [List.length_append,List.length_reverse,stack,train_size]
    unfold n;split <;> omega
  rw [←f.tail (by unfold n;omega),l]

theorem Growing.raw {i : Nat} (q : Growing x r z i) (l : 0<i) :
    frame x (96*i+8) (2-↑(r+152*i:Nat))=z := by
  rw [Ruler.add]
  have h := q.1
  have e : trit (frame x (96*i)) (r+152*i) 8=(if z then warm else cold) := by
    cases z with
    | false => exact h 8 (by change 8<12;decide)
    | true =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Train,if_pos rfl,Nat.add_comm 1 j,stack,append_train,
        List.reverse_append,List.append_assoc] at h
      rw [Nat.add_comm 1 j]
      exact h 8 (by rw [List.length_append,List.length_reverse,train_size];omega)
  rw [trit,Growth.triple] at e
  cases z <;> split at e <;> simp_all <;> split at e <;> simp_all

theorem activate (e : 2≤w) (h : Shows x w (trigger a))
    (d : drop (western x) w=plate b Wake.stock) :
    western (frame x 40) (w+30)=(a && b) ∧
    Signal (frame x 140) (w+223) (a && b) ∧
    ∀z,Signal (frame (force (frame x 40) (w+30) z) 100) (w+223) z := by
  obtain ⟨v,q,c⟩ := deliver e h d
  exact ⟨v,⟨by omega,q⟩,fun z => ⟨by omega,c z⟩⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
