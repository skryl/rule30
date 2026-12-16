import Rule30.CopperDeskRead

/-! A mismatch of the first pair locks by tick seven for every choice of the other pair and either polarity of its raw wire. -/
namespace Rule30.Copper.Desk
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k : Nat} {a b c d e : Bool}

abbrev jam (v t r : Nat) := (shield r).testBit ((evolve v t >>> (73-t))%512)=true ∧
  ∀i : Fin 73,i.val<73-t → (evolve v t).testBit i.val=bit (18+39*↑r+(↑i.val+↑t-73))

set_option maxHeartbeats 15000000 in
private theorem early : ∀a b c d e : Bool,a≠b → jam (amended a b c d e) 6 8 := by
  decide +kernel

set_option maxHeartbeats 15000000 in
private theorem all : ∀a b c d e : Bool,output a b c d e=false →
    jam (amended a b c d e) 21 1 := by
  decide +kernel

theorem Pad.stop (h : Pad x k a b c d) {t r : Nat}
    (l : t≤21) (phase : r%11=(t+2)%11) (u : jam (amended a b c d e) t r) :
    Cut.Locked (slide (run (change x k e) t) (base k+4)) r := by
  have z := (h.updated e).after t (m:=126-2*t) (by omega)
  constructor
  · intro i g
    rw [slide]
    by_cases v : i<1-↑t
    · have b := Cut.baseRun (h.lowerAt e) t (i+(base k+4)) (by omega)
      rw [b]
      exact same (by omega)
    let q : Fin 73 := ⟨(i+67-↑t).toNat,by omega⟩
    have b := z q.val (by unfold q;dsimp;omega)
    rw [show base k-63+↑t+↑q.val=i+(base k+4) by unfold q;dsimp;omega] at b
    rw [←b,u.2 q (by unfold q;dsimp;omega)]
    exact same (by unfold q;dsimp;omega)
  rw [slideWord,Cut.chip z (r:=73-t) (by omega) (by omega)]
  exact u.1

theorem Pad.firstReject (h : Pad x k a b c d) (g : a≠b) (e : Bool) :
    Cut.Locked (slide (run (change x k e) 6) (base k+4)) 8 :=
  h.stop (by decide) (by decide) (early a b c d e g)

theorem Pad.block (h : Pad x k a b c d) (g : output a b c d e=false) :
    Cut.Locked (slide (run (change x k e) 21) (base k+4)) 1 :=
  h.stop (by decide) (by decide) (all a b c d e g)

end Rule30.Copper.Desk
