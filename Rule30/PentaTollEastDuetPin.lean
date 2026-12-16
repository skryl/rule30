import Rule30.PentaTollEastDuetCore

namespace Rule30.Penta.Toll.East.Duet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! A width-six cone after the first admission determines the
second pin. A four-site guard makes the two adjacent bits independent. -/

open Plan.Packed (pack pack_bit pack_lt)

def code := join 1 426 face 2
def Set (x : Row) := Has x 0 428 code
def taps (x : Row) := pack (fun k => Ruler.frame x 2 (426+↑k)) 6
def scan (w : Nat) := evolve (join 1 426 (evolve code 2) w) 8
def first (x : Row) := Ruler.frame x 2 426
def second (x : Row) := Ruler.frame x 10 415
def input (x : Row) := label (first x) (second x)

theorem base (v : Fin 8) :
    agree 426 (evolve (join 1 428 code v.val) 2) (evolve code 2)=true :=
  by decide +revert +kernel

theorem gate (w : Fin 64) :
    agree 416 (scan w.val)
      (jam (label (w.val.testBit 0) ((scan w.val).testBit 415)))=true ∧
    (w.val.testBit 2≠w.val.testBit 3 → (scan w.val).testBit 415=(!w.val.testBit 1)) :=
  by decide +revert +kernel

variable {x : Row}

theorem Set.initial (h : Set x) : Has x 0 426 face :=
  (Has.split (m:=2) (n:=426) (a:=face) (b:=2) h).1

theorem Set.wake (h : Set x) : Has (Ruler.frame x 2) 0 432
    (join 1 426 (evolve code 2) (taps x)) := by
  let v : Fin 8 := ⟨group x,pack_lt _ _⟩
  have a := (Has.append h (rawCells x)).after (m:=426) 2 (by decide)
  have b : Has (Ruler.frame x 2) 0 426 (evolve code 2) := by
    intro k l
    rw [Ruler.frame,show 0+↑k+↑(2:Nat)=(0:Int)+↑(2:Nat)+↑k by omega]
    exact a.replace (Nat.le_refl _) (base v) k l
  apply b.append (m:=6)
  intro k l
  simp [taps,pack_bit,l]

theorem Set.swept (h : Set x) : Has (Ruler.frame x 10) 0 416 (scan (taps x)) := by
  have a := h.wake.after (m:=416) 8 (by decide)
  intro k l
  rw [show 10=2+8 by rfl,Ruler.add,Ruler.frame,
    show 0+↑k+↑(8:Nat)=(0:Int)+↑(8:Nat)+↑k by omega]
  exact a k l

theorem Set.started (h : Set x) : Has (Ruler.frame x 10) 0 416 (jam (input x)) := by
  have a : (taps x).testBit 0=first x := by rw [taps,pack_bit];rfl
  have b : (scan (taps x)).testBit 415=second x := h.swept 415 (by decide)
  rw [input,←a,←b]
  exact h.swept.replace (Nat.le_refl _) (gate ⟨taps x,pack_lt _ _⟩).1

theorem Set.parallel (h : Set x) (u : Ruler.frame x 2 428≠Ruler.frame x 2 429) :
    second x=(!Ruler.frame x 2 427) := by
  have v := (gate ⟨taps x,pack_lt _ _⟩).2
  have z : (scan (taps x)).testBit 415=second x := h.swept 415 (by decide)
  dsimp only at v
  rw [z,taps,pack_bit,pack_bit,pack_bit] at v
  exact v u

end Rule30.Penta.Toll.East.Duet
