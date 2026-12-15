import Rule30.DoubleTapeStationPacket

/-! A bare bit and its single guard may enter the stationary NAND
station. A prefix of zero digits copies the bit to the receiver.
All later commands, including the polarity site, are independent
of the bit and of its entire upper continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
open Ruler Receiver.Wave.Dispatch Routing.Op Two.Feedback.Five
set_option Elab.async false

def plug (n : Nat) (p : Bool) (y : Row) := Loop.pad n (feed p y)
def Wired (x : Row) (n : Nat) (p : Bool) (y : Row) :=
  LeftEq x (plug n p y) ∧ x 1=true ∧ (n=83 ∨ 608≤n)
def arm (n : Nat) (p : Bool) (s : Script) := plug n p (tape s 0)
abbrev Ready (x : Row) (n : Nat) (p : Bool) (s : Script) := Wired x n p (tape s 0)
def focus (x : Row) (n : Nat) := shift x (-↑(8*n:Nat))
def wait (n : Nat) := 8*n+303

variable {x : Row} {n : Nat} {p q u : Bool} {s : Script}

theorem Hit.live (h : Hit x (tape s 0) p q u) :
    Live (run x 303) s 0 (act p q) :=
  ⟨h.send.1,false,h.send.2⟩

theorem focus.later (x : Row) (n : Nat) :
    run (focus x n) (8*n)=Loop.later x n := by
  funext i
  rw [Loop.later,Guarded.after,shift,frame]
  change run (shift x _) _ _=run x _ _
  rw [show run (shift x (-↑(8*n:Nat))) (8*n) i=
    frame (shift x (-↑(8*n:Nat))) (8*n) (i-↑(8*n:Nat)) by
      rw [frame,Int.sub_add_cancel],move,shift,frame]
  congr 1
  omega

theorem Wired.hit {y : Row} (h : Wired x n p y) :
    ∃ u, Hit (run (focus x n) (8*n)) y p (x 0) u := by
  rw [focus.later]
  have e : LeftEq (Loop.later x n) (feed p y) ∧
      ∃ u, Fits (Loop.later x n) 0 305 (packet (x 0) u) := by
    obtain ⟨a,g,rfl|lo⟩ := h
    · exact Ring.ready a g
    exact Loop.pad.ready a g lo
  obtain ⟨a,u,b⟩ := e
  exact ⟨u,a,b⟩

theorem Ready.live (h : Ready x n p s) :
    Live (run (focus x n) (wait n)) s 0 (act p (x 0)) := by
  obtain ⟨_,f⟩ := h.hit
  rw [wait,run_add]
  exact f.live

theorem Ready.polarity (h : Ready x n p s) (v : Bool) :
    let y := run (focus x n) (8*n)
    y (-7)=p ∧ y 0=x 0 ∧ Live (run (edit y v) 303) s 0 (act v (x 0)) := by
  obtain ⟨_,f⟩ := h.hit
  exact ⟨f.read.1,f.read.2,(f.edit v).live⟩

def write (x : Row) (v : Bool) : Row := fun i => if i=0 then v else x i

theorem Ready.write (h : Ready x n p s) (v : Bool) :
    Live (run (focus (Port.write x v) n) (wait n)) s 0 (act p v) := by
  have r : Ready (Port.write x v) n p s := by
    refine ⟨?_,h.2⟩
    intro i hi
    rw [Port.write,if_neg (by omega),h.1 i hi]
  simpa only [show Port.write x v 0=v from if_pos rfl] using r.live

theorem Ready.count (h : Ready x n p high) (t : Nat) :
    alarm.fires (run (focus x n) (wait n+t)) ↔
    ∃ k, t=606*k+offset (act p (x 0)) := by
  rw [run_add,h.live.count]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
