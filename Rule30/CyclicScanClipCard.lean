import Rule30.CyclicScanClipReturn

/-! An active visit removes one payload and stores its complement behind the second payload. An idle visit preserves both. Either visit takes the same time and all four inputs use the same western supply. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def rotate (live : Bool) (z : Bits) : Bits := if live then (z.2,!z.1) else z
def plate (live : Bool) (y : Row) := (front live).load (tail live y)
def Active (live : Bool) (x y : Row) (z : Bits) :=
  Twin.Station x (plate live y) (store z)

variable {x y : Row} {n : Nat} {z : Bits} {live : Bool}

theorem result (live : Bool) (z : Bits) : action live (raw live z)=store (rotate live z) := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> cases live <;> decide

theorem restore (z : Bits) : store (split z)=z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem shared (live : Bool) (h : Pins x n y) :
    Pins (plate live x) (period+n) (plate live y) := by
  have g := Routing.Op.preserve (Twin.directSafe (mode live) true) (tailSame live h)
  rw [show (Twin.op (mode live) true).width=26 by rfl,
    show 26+(13146+n)=period+n by unfold period;omega] at g
  exact g

theorem transfer (h : Active live x y z) :
    Twin.Station (run x period) y (store (rotate live z)) := by
  rw [←result]
  exact stationary (ordinary (live:=live) (z:=z) (y:=tail live y) h)

theorem replace (h : Active true x y z) (u : Bool) :
    Twin.Station (resume x u) y (store (z.2,u)) := by
  exact resumed (live:=true) (socket (z:=z) (y:=tail true y) h u)

theorem total (live : Bool) (h : Twin.Station x (plate live y) z) :
    Twin.Station (run x period) y (store (rotate live (split z))) := by
  apply transfer (z:=split z)
  rwa [Active,restore]

def card (live : Bool) : Shuttle.Card where
  ticks := period
  positive := by decide
  load := plate live
  transform z := store (rotate live (split z))
  pins := shared live
  returns := total live

theorem correct (live : Bool) (z : Bits) :
    (card live).transform (store z)=store (rotate live z) := by
  change store (rotate live (split (store z)))=_
  rw [unpack]

end Rule30.CyclicScan.Clip
