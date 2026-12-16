import Rule30.DoubleRelayBobbinTrackSevenWheelFerryTail

/-! An actual Duo read drives the selected transition at the appointed turn. The recurring physical detector is specified at every tick from the following turn onward. -/
namespace Rule30.TrackChime.Seven.Wheel.Ferry
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

open Beacon.Long (test count)

namespace Ticket
variable (s : Ticket) (p : Program) (a : Harbor.Lane)
def result := p.next (phase s.turn) (Harbor.state a) s.bit

variable {H : Prop} (h : Emitter s.P s.v H)
include h

theorem equipped : Equipped (s.install p a) p (s.turn+1) (s.result p a) :=
  s.enter p a h

theorem finite :
    Post.finite (s.install p a) (1048576*(s.turn+1)+7340032) ∧
    ∃m : Nat,∀j : Int,↑m<j → s.install p a j=false := by
  refine ⟨(s.equipped p a h).exterior,?_⟩
  refine ⟨(TrackOrigin.tag (Duo.program s.P) (Duo.tape s.v)).length+1,?_⟩
  intro j l
  rw [s.literal p a j (by omega),source,East.row,TrackOrigin.literalRow]
  exact TrackOrigin.tail _ _ _ (by omega)

theorem head :
    Diagonal.data (s.install p a) s.turn=ForwardLoom.Spur.heads (Duo.program s.P) (Duo.tape s.v) s.i :=
  (s.column p a h).1.trans (Duo.actual h true s.i)

theorem change :
    run (s.edited p a) (flight s.n s.hops+662) 17= !Diagonal.data (s.install p a) s.turn ∧
    run (s.edited p a) (flight s.n s.hops+663) 17=true := by
  rw [(s.column p a h).1]
  exact ⟨(s.veto p a h).data,(s.veto p a h).enable⟩

theorem first (dense : Bool) :
    test count dense (s.install p a) (1048576*(s.turn+1)+15679) ↔ s.result p a=3 := by
  rw [(s.equipped p a h).watch dense 0 15679 (by decide)]
  exact and_iff_left rfl

theorem confirm (dense : Bool) :
    test count dense (s.install (receiver true) 1) (1048576*(s.turn+1)+15679) ↔
      s.bit=true ∧ East.tick s.P s.v s.i%7=0 := by
  rw [s.first _ _ h,←s.phase_eq]
  change (pair 4 0).next _ 1 s.bit=3 ↔ _
  cases e : s.bit <;> simp [pair]
  split <;> simp_all

theorem forever (dense : Bool) (b : s.bit=true) (r : East.tick s.P s.v s.i%7=0)
    (n : Nat) :
    test count dense (s.install (receiver true) 1) (1048576*(s.turn+1+n)+15679) :=
  (s.equipped _ _ h).alarm dense ((s.first _ _ h dense).mp
    ((s.confirm h dense).mpr ⟨b,r⟩)) n

theorem wired :
    Diagonal.data (s.install (receiver true) a) s.turn=
      ForwardLoom.Spur.heads (Duo.program s.P) (Duo.tape s.v) s.i ∧
    Diagonal.enable (s.install (receiver true) a) s.turn=true ∧
    Equipped (s.install (receiver true) a) (receiver true) (s.turn+1)
      (s.result (receiver true) a) :=
  ⟨s.head (receiver true) a h,(s.column (receiver true) a h).2,
    s.equipped (receiver true) a h⟩

end Ticket

namespace Script
variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (c : Two.Config (Fin n))

def ticket (i k : Nat) : Ticket :=
  ⟨Edge.Script.P,Edge.Script.word q c,i+1,k+1,Edge.Script.tuned,by omega,by omega⟩

theorem wired (i k : Nat) (a : Harbor.Lane) :
    let s := ticket q c i k
    Diagonal.data (s.install (receiver true) a) s.turn=
      ForwardLoom.Spur.heads Edge.Script.program (Edge.Script.tape q c) (i+1) ∧
    Diagonal.enable (s.install (receiver true) a) s.turn=true ∧
    Equipped (s.install (receiver true) a) (receiver true) (s.turn+1)
      (s.result (receiver true) a) := by
  let s := ticket q c i k
  have h : Emitter s.P s.v (Halts (Two.step q) (Two.stopped q) c) := by
    dsimp only [s,ticket]
    exact Edge.Script.correct q c
  have f := s.wired a h
  dsimp only [s,ticket,Edge.Script.program,Edge.Script.tape] at f ⊢
  exact f

end Script

end Rule30.TrackChime.Seven.Wheel.Ferry
