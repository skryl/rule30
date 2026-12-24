import Rule30.CouplerStripeSwitchRegisterLoad
import Rule30.CouplerStripeSwitchRegisterMasks

/-! Only a fixed suffix of time matters. At its start the
three bits still agree with their trajectory on the idle sheet. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program representative)
open Carrier (ray)

abbrev Bits := Bool × Bool × Bool

def values (x : Row) : Bits := (x 307,x 306,x 305)
def wires (x : Row) := (x 308,x 309)
def pair (z i : Nat) := (z.testBit (2*i),z.testBit (2*i+1))

variable {w n : Nat} {m : Row} {a : Program} {p : Bool × Bool}

theorem Comes.same (h : Comes a n p) :
    values (right (load w m a) (time n-84))=values (right (idle w m) (time n-84)) := by
  have z := h.bound
  rw [values,values,h.wait _ 307 (by omega),h.wait _ 306 (by omega),h.wait _ 305 (by omega)]

theorem Comes.signal (h : Comes a n p) (i : Nat) (u : i<168) :
    right (load w m a) (time n-84+i/2) (308+↑(i%2:Nat))=(mask p).testBit i := by
  have z := h.bound
  have v := mask_at p ⟨i,u⟩
  change (mask p).testBit i=(Arrival.later _ (i/2%14)).testBit i at v
  rw [h.settled _ _ (140+↑i) (by omega) (by omega) (by omega) (by omega),
    v,Arrival.follow,←Triple.actual,
    show (time n-84+i/2)%14=i/2%14 by unfold time at *;omega]

theorem Comes.controls (h : Comes a n p) (i : Nat) (u : i<84) :
    wires (right (load w m a) (time n-84+i))=pair (mask p) i := by
  have b := h.signal (w:=w) (m:=m) (2*i) (by omega)
  have c := h.signal (w:=w) (m:=m) (2*i+1) (by omega)
  rw [show 2*i/2=i by omega,show (308:Int)+↑(2*i%2:Nat)=308 by omega] at b
  rw [show (2*i+1)/2=i by omega,show (308:Int)+↑((2*i+1)%2:Nat)=309 by omega] at c
  rw [wires,b,c,pair]

theorem plain (n : Nat) (z : 490≤time n) (i : Nat) (u : i<168) :
    right (idle w m) (time n-84+i/2) (308+↑(i%2:Nat))=blank.testBit i := by
  have v := blank_at ⟨i,u⟩
  change blank.testBit i=bit (template (140+↑i)) (i/2) at v
  rw [(untouched m w).after _ _ (by omega),west,evolves,v,template,template,
    show address (308+↑(i%2:Nat)+2*↑(time n-84+i/2:Nat))=address (140+↑i) by
      unfold address
      unfold time at *
      omega,
    bit,bit,show (time n-84+i/2)%7=i/2%7 by unfold time at *;omega]

theorem quiet (n : Nat) (z : 490≤time n) (i : Nat) (u : i<84) :
    wires (right (idle w m) (time n-84+i))=pair blank i := by
  have b := plain (w:=w) (m:=m) n z (2*i) (by omega)
  have c := plain (w:=w) (m:=m) n z (2*i+1) (by omega)
  rw [show 2*i/2=i by omega,show (308:Int)+↑(2*i%2:Nat)=308 by omega] at b
  rw [show (2*i+1)/2=i by omega,show (308:Int)+↑((2*i+1)%2:Nat)=309 by omega] at c
  rw [wires,b,c,pair]

end Rule30.WriteChain.Switch.Register
