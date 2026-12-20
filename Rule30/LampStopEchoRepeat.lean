import Rule30.LampStopEchoSlide

/-!
A single static test works for every pulse count, including
counts outside the 56-pulse alignment. On an infinite idle
stream it is silent forever. After a finite terminator it
succeeds arbitrarily late, without an observer counting pulses.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

variable {x : Row} {w B t : Nat} {j : Int}

def start (B : Nat) := 12*(B%56)+Post.start (B/56)
def place (w : Nat) : Int := -↑w-759

theorem often (a : Armed x w B) (j : Int) (t : Nat) :
    ∃s,t≤s ∧ Fires (Rule30.run x s) j := by
  let k := moves j w B+t
  have z : markAt w B k≤j := by unfold markAt k moves;omega
  obtain ⟨s,l,_,h⟩ := reaches z (broken a k)
  exact ⟨s,by unfold showAt k at l;omega,h⟩

private theorem translate (x : Row) (p w t : Nat) (i : Int) :
    frame (align (frame x p) w) t i=frame x (p+t) (36-↑w+i) := by
  rw [Ruler.add,align,Ruler.frame,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    Int.add_assoc]

theorem approach (a : Armed x w B) (l : t<start B) (g : j+↑w≤ -550) :
    frame (Rule30.run x t) 12 j=Rule30.run x t j := by
  let p := 12*(B%56)
  by_cases b : t<p
  · have d := steady a.1 (B:=B) (Meet.take a.2.1) a.2.2 (t:=t) (r:=j-↑t)
      (by unfold p at b;omega) (by omega)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,show j-↑t+↑(t+12:Nat)=j+↑(12:Nat) by omega,
      Rule30.run_add] at d
    exact d
  have e := wait (i:=B%56) a (by omega)
  rw [show B-B%56=4*(14*(B/56)) by omega] at e
  have u : At (frame x p) w (14*(B/56)) := ⟨e.1,e.2.1,e.2.2⟩
  have h := Post.drive (alignAt u) (t:=t-p) (r:=j+↑w-36-↑t)
    (by unfold p;unfold start at l;omega) (by omega)
  rw [translate,translate,show p+(t-p+12)=t+12 by omega,show p+(t-p)=t by omega,
    show (36:Int)-↑w+(j+↑w-36-↑t)=j-↑t by omega,Ruler.frame,Ruler.frame,
    Int.sub_add_cancel,show j-↑t+↑(t+12:Nat)=j+↑(12:Nat) by omega,Rule30.run_add] at h
  exact h

theorem absent (a : Armed x w B) (l : t<start B) (g : j+↑w≤ -551) :
    ¬Fires (Rule30.run x t) j := by
  rw [Fires,approach a l (by omega),approach a l (by omega)]
  simp

theorem window (a : Armed x w B) :
    ∃t,start B+1440≤t ∧ t≤start B+2887 ∧ Fires (Rule30.run x t) (place w) := by
  obtain ⟨t,q,r,h⟩ := reachesAt a (place w)
  have z : 3*(B/56)≤moves (place w) w B ∧ moves (place w) w B≤3*(B/56)+3 ∧
      (place w-markAt w B (moves (place w) w B)).toNat≤223 := by
    unfold moves place markAt
    omega
  unfold showAt at q r
  exact ⟨t,by unfold start Post.start;omega,by unfold start Post.start;omega,h⟩

theorem dichotomy (a : Armed x w B ∨ Dormant x w) :
    (∃t,Fires (Rule30.run x t) (place w)) ↔ Armed x w B := by
  constructor
  · rintro ⟨t,h⟩
    exact a.resolve_right (fun u=>quiet u _ (by unfold place;omega) t h)
  intro h
  exact rings h _

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
