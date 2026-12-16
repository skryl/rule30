import Rule30.CopperLoomProbe

/-! A successful decision sends a traveling profile. A rejection closes a permanent shield, including against arbitrary later disturbances to the east. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k m : Nat} {a b c : Bool}

set_option maxHeartbeats 3000000 in
private theorem launched : ∀a b c : Bool,(a || b)=true → output a b c=true →
    let v := evolve (amended a b c) 23
    (v >>> 24)%2^10=320 ∧
    ∀i : Fin 24,v.testBit i.val=bit (23+↑i.val) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem shielded : ∀a b c : Bool,(a || b)=true → output a b c=false →
    let v := evolve (amended a b c) 6
    (shield 6).testBit ((v >>> 51)%512)=true ∧
    ∀i : Fin 51,v.testBit i.val=bit (18+39*6+(↑i.val-51)) := by
  decide +kernel

theorem Pad.send (h : Pad x k a b) (d : (a || b)=true) (e : output a b c=true) :
    Cut.PulseAt (run (change x k c) 23) (base k) false := by
  have z := (h.updated c).after 23 (m:=34) (by decide)
  have f := launched a b c d e
  constructor
  · intro i l
    by_cases g : i<base k-23
    · rw [Cut.baseRun (h.lowerAt c) 23 _ (by omega)]
      exact same (by omega)
    let q : Fin 24 := ⟨(i-(base k-24)).toNat,by omega⟩
    have t := z q.val (by omega)
    rw [show base k-47+↑(23:Nat)+↑q.val=i by unfold q;dsimp;omega] at t
    rw [←t,show 47+(i-base k)=23+↑q.val by unfold q;dsimp;omega]
    exact f.2 q
  rw [Cut.chip z (r:=24) (by omega) (by decide)]
  exact f.1

theorem Pad.lock (h : Pad x k a b) (d : (a || b)=true) (e : output a b c=false) :
    Cut.Locked (slide (run (change x k c) 6) (base k+4)) 6 := by
  have z := (h.updated c).after 6 (m:=68) (by decide)
  have f := shielded a b c d e
  constructor
  · intro i l
    rw [slide]
    by_cases g : i< -10
    · rw [Cut.baseRun (h.lowerAt c) 6 _ (by omega)]
      exact same (by omega)
    let q : Fin 51 := ⟨(i+45).toNat,by omega⟩
    have t := z q.val (by omega)
    rw [show base k-47+↑(6:Nat)+↑q.val=i+(base k+4) by unfold q;dsimp;omega] at t
    rw [←t,f.2 q]
    exact same (by unfold q;dsimp;omega)
  rw [slideWord,Cut.chip z (r:=51) (by omega) (by decide)]
  exact f.1

theorem Pad.secure (h : Pad x k a b) (d : (a || b)=true) (e : output a b c=false)
    {j : Int} (l : j<base k+10) (t : Nat) :
    run (change x k c) (6+t) j=bit (38+j+39*↑(16+t:Nat)) := by
  have u := (h.lock d e).keep (by decide) t
  rw [slideRun,←run_add] at u
  have g := u.1 (j-(base k+4)) (by omega)
  rw [slide,Int.sub_add_cancel] at g
  rw [g];exact same (by unfold base;omega)

end Rule30.Copper.Loom
