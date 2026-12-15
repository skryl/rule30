import Rule30.DoubleTapePentRadixClockColumn
import Rule30.DoubleTapePentColumnAgreement

/-!
Whole-column control through a FIFO intervention. The input pins
suffice to recover the later column, even during the partial pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
open Two.Feedback Control Routing.Op Ruler
open Five.Guarded (after_after)
open Beat (trace)
set_option Elab.async false

def turnAt (p : Cycle) (i : Nat) := route (mark p i) (p.rulesAt i)
def receive (p : Cycle) (i : Nat) (q : Bits) :=
  decode ((turnAt p i).action (result q))
def tail (p : Cycle) (i : Nat) := Stream.tape (stream p) (i+1)
def Staged (p : Cycle) (i : Nat) (x : Row) (q : Bits) :=
  Pending (shift x (-253)) (Dense.load (turnAt p i).tape (supply 464 (tail p i))) q
def date (i : Nat) := 6566*i+545
def issued (p : Cycle) (s : State) (i : Nat) := run (board p s) (date i)

variable {p : Cycle} {s : State} {i t : Nat} {x y : Row} {q b : Bits}

theorem offer (p : Cycle) (s : State) (i : Nat) :
    Staged p i (issued p s i) (pins (state p s i)) := by
  have h := live p s i
  have a := Loop.released (p:=stream p i) h.prepared h.2
  rw [Loop.drift,regular p i] at a
  change (device.seq (turnAt p i)).Live (port (run (board p s) (6566*i)) 41)
    (supply 464 (tail p i)) (label (state p s i)) at a
  have e := pending (s:=label (state p s i))
    (y:=Dense.load (turnAt p i).tape (supply 464 (tail p i))) a.split.1
  have d : write (port (run (board p s) (6566*i)) 41)=shift (issued p s i) (-253) := by
    rw [write,at533,after_after,issued,date,run_add]
    funext j
    rw [Five.Guarded.after,shift,frame,shift]
    congr 1;omega
  rwa [d] at e

theorem Staged.pair (h : Staged p i x q) : x (-253)=q.1 ∧ x (-250)=q.2 := Pending.raw h

theorem Staged.read (h : Staged p i x q) : run x 4 (-251)=q.1 ∧ run x 5 (-251)=q.2 := by
  have e := Pending.read h
  rw [show run (shift x (-253)) 4=shift (run x 4) (-253) from by
    funext j;exact Recurrent.translate x 4 253 j,
    show run (shift x (-253)) 5=shift (run x 5) (-253) from by
    funext j;exact Recurrent.translate x 5 253 j] at e
  exact e

theorem Staged.edit (h : Staged p i x q) (right : Bool) :
    Staged p i (Recurrent.toggle x (position right)) (flip right q) := by
  have e := Pending.edit h right
  have a : Recurrent.toggle (shift x (-253)) (pin right)=
      shift (Recurrent.toggle x (position right)) (-253) := by
    funext j
    simp only [Recurrent.toggle,shift,position]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  rwa [a] at e

theorem Staged.answer (h : Staged p i x q) :
    PeriodTest.Answer (run x 118) (tail p i) (receive p i q) := by
  have a := Pending.answer h
  have c := (turnAt p i).run a
  change Five.Held (Recurrent.frame _ (turnAt p i).cost) _ _ at c
  rw [show (turnAt p i).cost=7 from cost _ _,←Recurrent.frame_add,
    Three.Cards.recurrent_after,face,
    show shift x (-253)=Five.Guarded.after x 0 253 from by
      funext j;simp [Five.Guarded.after,shift,frame,run],
    after_after,after_after] at c
  rw [PeriodTest.Answer,PeriodTest.align,Three.Cards.run_after,after_after,receive,encode_decode]
  exact c

theorem Staged.send (h : Staged p i x q) :
    Stream.Ready (stream p) (i+1) (run x 6021) (receive p i q) := by
  have e := Pent.send (q:=receive p i q) (d:=464) (y:=tail p i) h.answer
  dsimp only at e
  rw [PeriodTest.align,Three.Cards.run_after,after_after,after_after,
    show 118+(0+(455+Quad.time 464))=6021 by rfl,
    show 118+(308+(611+Quad.cells 464))=6021 by rfl,←Three.Cards.run_after] at e
  exact e

private theorem Staged.lane (h : Staged p i x q) :
    LeftEq (shift (run x 1) (-254))
      (Dense.load (rest++(turnAt p i).tape) (supply 464 (tail p i))) := by
  rw [Five.Device.tape_append]
  have e := Pending.tape h
  have a : face (shift x (-253))=shift (run x 1) (-254) := by
    funext j
    rw [face,Five.Guarded.after,shift,frame,shift]
    change run (fun u => x (u-253)) 1 _=_
    rw [Recurrent.translate]
    congr 1;omega
  rwa [a] at e

theorem Staged.same (h : Staged p i x q) (a : Staged p i y q) (l : 0<t) :
    trace x t=trace y t := by
  by_cases early : t<118
  · have s : (rest++(turnAt p i).tape).all Dense.safe=true := by
      rw [List.all_append,(turnAt p i).safe]
      decide +kernel
    have c : (rest++(turnAt p i).tape).length=9 := by
      rw [List.length_append,show (turnAt p i).tape.length=7 from cost _ _]
      rfl
    have u := PeriodTest.shield s h.lane a.lane (-281) (by rw [c];decide)
      (t:=t-1) (by rw [c];omega)
    change run (fun j => run x 1 (j-254)) (t-1) _=
      run (fun j => run y 1 (j-254)) (t-1) _ at u
    rw [Recurrent.translate,Recurrent.translate,←run_add,←run_add,Nat.add_sub_of_le l] at u
    exact u
  by_cases middle : t<6021
  · have e := h.answer.same a.answer
      (Stream.supply (stream p) (i+1)) Iff.rfl (t:=t-118) (by omega)
    rw [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega)] at e
    exact e
  have e := PeriodTest.same (regular p) h.send a.send (t-6021)
  rw [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega)] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
