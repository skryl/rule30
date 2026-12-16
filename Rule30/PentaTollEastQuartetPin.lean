import Rule30.PentaTollEastQuartetChart

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! The prefix digit is formed inside the moving frame.
At entry only the two guard cells and the western face are fixed. -/

open Plan.Packed (pack pack_bit pack_lt)

def code := join 1 426 face 2
def digit (v : Nat) := decode (v.testBit 0) (v.testBit 1) (v.testBit 2)
def taps (x : Row) := pack (fun k => Ruler.frame x 2 (426+↑k)) 3
def input (x : Row) := digit (taps x)
def Set (x : Row) := Has x 0 428 code

theorem table (v w : Fin 8) :
    span (digit w.val) ≤ 429 ∧
    agree (span (digit w.val))
      (join 1 426 (evolve (join 1 428 code v.val) 2) w.val) (jam (digit w.val))=true :=
  by decide +revert +kernel

theorem raw (x : Row) :
    input x=decode (Ruler.frame x 2 426) (Ruler.frame x 2 427) (Ruler.frame x 2 428) := by
  rw [input,digit,taps,pack_bit,pack_bit,pack_bit]
  rfl

variable {x : Row}

theorem Set.started (h : Set x) :
    Has (Ruler.frame x 2) 0 (span (input x)) (jam (input x)) := by
  let v : Fin 8 := ⟨group x,pack_lt _ _⟩
  let w : Fin 8 := ⟨taps x,pack_lt _ _⟩
  have a := (Has.append h (rawCells x)).after (m:=426) 2 (by decide)
  have b : Has (Ruler.frame x 2) 0 426 (evolve (join 1 428 code v.val) 2) := by
    intro k l
    rw [Ruler.frame,show 0+↑k+↑(2:Nat)=(0:Int)+↑(2:Nat)+↑k by omega]
    exact a k l
  have e : Has (Ruler.frame x 2) 426 3 (taps x) := by
    intro k l
    simp [taps,pack_bit,l]
  exact (b.append e).replace (table v w).1 (table v w).2

theorem Set.initial (h : Set x) : Has x 0 426 face := (Has.split (m:=2) (n:=426) (a:=face) (b:=2) h).1

end Rule30.Penta.Toll.East.Quartet
