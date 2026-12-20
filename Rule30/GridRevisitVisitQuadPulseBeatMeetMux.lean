import Rule30.GridRevisitVisitQuadPulseBeatMeetInvert

/-!
Select between two arbitrary reload sizes with the live marker. A pre-existing count stays intact and receives the selected addition. Once the count is emitted the installer supplies the exact next tape, independently of the choice.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Mux
open Ruler (frame)
open Three (western)
open Twin.Stage

def arm (lo hi : Nat) (s : Tape) :=
  Charge.bank (8*hi) (Reset.invert (Charge.bank (8*lo) (Reset.setup s)))

def ticks (lo hi : Nat) := 300+768*(lo+hi)
def span (lo hi : Nat) := 444+1216*(lo+hi)

variable {x s : Tape} {n i lo hi : Nat} {b : Bool}

theorem transfer (hn : 2≤n) (h : Running x n (8*i) (!b)) (d : drop x n=arm lo hi s) :
    Future (steps x (ticks lo hi)) (n+span lo hi)
      ((stack (8*(i+(if b then hi else lo)))).reverse++fence) ∧
    drop (steps x (ticks lo hi)) (n+span lo hi)=s := by
  obtain ⟨a,f⟩ := Reset.add (m:=8*hi)
    (s:=Reset.invert (Charge.bank (8*lo) (Reset.setup s))) hn h d
  obtain ⟨c,g⟩ := Reset.invert_ok (by omega) a f
  rw [Bool.not_not] at c
  obtain ⟨p,t⟩ := Reset.add (by omega) c g
  rw [show 8*i+(if (!b) then 0 else 8*hi)+(if b then 0 else 8*lo)=
    8*(i+(if b then hi else lo)) by cases b <;> simp <;> omega] at p
  have q := Reset.convert (by omega) p t
  rw [←steps_add,←steps_add,←steps_add,
    show 96*(8*hi)+(60+(96*(8*lo)+240))=ticks lo hi by unfold ticks;omega,
    show n+152*(8*hi)+90+152*(8*lo)+354=n+span lo hi by unfold span;omega] at q
  exact q

theorem route {y : Row} {w : Nat} (e : 2≤w) (q : Sent y w (!b) (arm lo hi s)) :
    Remain (frame y (ticks lo hi)) (w+span lo hi) (if b then hi else lo) ∧
    drop (western (frame y (ticks lo hi))) (w+span lo hi)=s := by
  let n := 100+2*(ticks lo hi)+192*(lo+hi)
  have v := view y n
  have l : (Field.register (!b)).length≤12 := by cases b <;> decide
  have f := (v.history e (u:=Field.register (!b)) (by unfold n;omega)).mpr q.1
  obtain ⟨u,r⟩ := transfer (i:=0) (by omega) ⟨rfl,⟨f⟩⟩ ((v.tail (w:=w) (by omega)).trans q.2)
  rw [Nat.zero_add] at u
  rw [Nat.add_assoc] at u r
  refine ⟨((v.advance (ticks lo hi)).history (by omega) ?_).mp u,?_⟩
  · rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
    unfold n;split <;> omega
  rw [←(v.advance (ticks lo hi)).tail (by unfold n;omega)];exact r

end Quad.Pulse.Beat.Toggle.Meet.Lane.Mux

end Rule30.Grid.Revisit.Visit
