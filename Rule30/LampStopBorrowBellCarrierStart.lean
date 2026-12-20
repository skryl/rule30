import Rule30.LampStopBorrowBellCarrierTrace
import Rule30.Packet

/-!
A repeated Bell command may be quiet or report every 28
ticks. Two successive words determine its initial trit column.
The rest of the orbit is unconstrained to the east.
-/
namespace Rule30.LampStop.Borrow.Bell.Carrier
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 95000000
set_option maxRecDepth 12000

def base (a : Bool) : Source := fun _=>(a,false)
def reel (a : Bool) := stream (base a) 0

def start (a : Bool) : Pair :=
  if a then (268340283,268369723) else (268018504,268419022)
def patch (a : Bool) := if a then 0x8aaaaaa80ef609 else 0xaaaaaa2bf5b43

private theorem installed : ∀a : Bool,∀i : Fin 56,
    (patch a).testBit i.val=build (base a) 0 2 (-55+↑i.val) := by
  decide +kernel

private theorem edge : ∀a : Bool,∀t : Fin 28,
    let p := Packet.evolve (patch a) t.val
    p.testBit (27-t.val)=(start a).1.testBit t.val ∧
    (p.testBit (27-t.val) || p.testBit (28-t.val))=(start a).2.testBit t.val := by
  decide +kernel

theorem band (a : Bool) : Has (reel a) (-55) 56 (patch a) := by
  intro i l
  rw [reel,stream]
  exact (installed a ⟨i,l⟩).trans
    (agree (base a) 0 2 ((-(-55+↑i:Int)).toNat/28+1) (-55+↑i) (by omega) (by omega) (by omega))

variable {x : Row} {a : Bool}

theorem rolling (h : Fits x (reel a)) (n : Nat) : Fits (run x (28*n)) (reel a) := by
  have u := at_record (f:=base a) (n:=0) h n
  have e : stream (base a) (0+n)=stream (base a) 0 := same (fun _=>rfl)
  rwa [e] at u

theorem launch (h : Fits x (reel a)) : Tape x (-28) (start a) := by
  intro t
  let r := t%28
  have l : r=t%28 := rfl
  have u : r<28 := by omega
  have q : Has (run x (28*(t/28))) (-55) 56 (patch a) := by
    intro i g
    rw [rolling h _ _ (by omega)]
    exact band a i g
  have e := q.after (m:=29-r) r (by omega)
  have b := e (27-r) (by omega)
  have c := e (28-r) (by omega)
  rw [←run_add,show 28*(t/28)+r=t by omega,
    show (-55:Int)+↑r+↑(27-r:Nat)= -28 by omega] at b
  rw [←run_add,show 28*(t/28)+r=t by omega,
    show (-55:Int)+↑r+↑(28-r:Nat)= -28+1 by omega] at c
  rw [←b,←c]
  exact edge a ⟨r,u⟩

end Rule30.LampStop.Borrow.Bell.Carrier
