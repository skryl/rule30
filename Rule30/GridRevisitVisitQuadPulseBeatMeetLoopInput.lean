import Rule30.GridRevisitVisitQuadPulseBeatMeetLoopStock

/-!
All inputs have the same initial countdown cut at ray 36 and the identical program half-line. The east end is aligned to the same absolute period-20 phase for each input.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Loop
open Ruler (frame)
open Three (East western)
open Nest (inner growing)

def shift (h : Nat) := 6080*(h/45+1)
def phase (h : Nat) := 45-h%45
def origin (h : Nat) (s : Tape) :=
  board (Rec.concat (western (inner (phase h))) (shift h+36) s)
def install (h : Nat) (s : Tape) : Row := fun p => origin h s (p-↑(shift h))

theorem look (h : Nat) (s : Tape) (t : Nat) (p : Int) :
    frame (install h s) t p=frame (origin h s) t (p-↑(shift h)) := by
  induction t generalizing p with
  | zero => rw [Ruler.origin,Ruler.origin];rfl
  | succ t ih =>
    rw [Three.drift,Three.drift,ih,ih,ih,show p+1-↑(shift h)=p-↑(shift h)+1 by omega,
      show p+2-↑(shift h)=p-↑(shift h)+2 by omega]

theorem east (h : Nat) (s : Tape) (i : Int) (l : ↑(shift h)<i) :
    install h s i=Three.wind 4 i := by
  have q : East (origin h s) 4 := (installed _).1
  rw [install,q _ (by omega)]
  unfold Three.wind Three.phaseBit
  rw [show (i-↑(shift h)-1).toNat%20=(i-1).toNat%20 by unfold shift at *;omega]

theorem ready (h : Nat) (s : Tape) : Machine (install h s) 36 h s := by
  let w := shift h+36
  have f : Front (runFrom false) w (8*(phase h+h)) true := by
    have e := beyond (40*(h/45+1)-1)
    rw [show 40*(h/45+1)-1+1=40*(h/45+1) by omega,
      show port (40*(h/45+1))=w by unfold port w shift;omega,
      show 9*(40*(h/45+1))=8*(phase h+h) by unfold phase;omega] at e
    exact e
  have a : Remain (inner (phase h)) w h := Remain.advance (k:=phase h) f.2.1
  have e : ∀p : Int,p≥1-↑w → origin h s p=inner (phase h) p := by
    intro p l
    by_cases z : 0<p
    · exact ((installed _).1 p z).trans ((growing _).1 p z).symm
    let r := (-p).toNat
    rw [show p= -↑r by unfold r;omega]
    change western (origin h s) r=western (inner (phase h)) r
    rw [origin,(installed _).2]
    exact if_pos (show r<w by unfold r;omega)
  refine ⟨by decide,?_,?_⟩
  · intro t l
    rw [←a t l,trit,trit,look,look,
      show (2-↑(36:Nat)-↑(shift h):Int)=2-↑w by unfold w;omega,
      show (1-↑(36:Nat)-↑(shift h):Int)=1-↑w by unfold w;omega,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  have q : drop (western (origin h s)) w=s := by rw [origin,(installed _).2];exact Rec.tail _ _ _
  funext i
  rw [drop,western,install,
    show (-↑(36+i:Nat)-↑(shift h):Int)= -↑(w+i:Nat) by unfold w;omega]
  exact congrFun q i

end Quad.Pulse.Beat.Toggle.Meet.Lane.Loop

end Rule30.Grid.Revisit.Visit
