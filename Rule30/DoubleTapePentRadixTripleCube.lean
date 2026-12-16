import Rule30.DoubleTapePentRadixTripleExample

/-! Three independent input sites on the same initial row. The high
bit of the first command and two cells of its eastern packet supply
all eight labels. No other cell depends on any of the three inputs. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
open Pair (bits)
open Fir (view)
open Recurrent (frame)
open Opcode (trail dest)
open Seven (rotate)
open Tag (original original_live rules)
open Ivy.Bud (check)
open Two.Feedback.Control.Dense (Steps)

def payload (j k : Bool) := 19+4*j.toNat+8*k.toNat
def decoded (h j k : Bool) := bits h k (j ^^ (!k))
def raw (h j k : Bool) : Row := fun z =>
  if z<4290 then Tag.Head.first original h z else (payload j k).testBit (z-4290).toNat
def rest := tapeA Tag.issue (Station.deck (stream rules) 1)
def code (h : Bool) := batch (Opcode.key h::trail) (link (link rest))
def routeSteps : Steps := [46,39,32,25,18,11].map (fun n => (n,"1111111111111"))

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem verified (h j k : Bool) :
    check (width (dest (decoded h j k))) (data (dest (decoded h j k)))
      (Opcode.key h::trail) routeSteps 53 (payload j k)=true := by
  decide +revert +kernel

theorem west (h j k : Bool) :
    Routing.Op.LeftEq (view (raw h j k) 4290) (code h) := by
  intro i l
  rw [view,raw,if_pos (by omega)]
  exact (Tag.Head.issued original_live h).suffix i l

theorem head (h j k : Bool) :
    Commands.Issued (raw h j k) 4289 (link (link rest)) h := by
  refine ⟨?_,?_,west _ _ _⟩
  · rw [raw,if_pos (by decide)]
    exact (Tag.Head.issued original_live h).bit
  intro i l
  rw [raw,if_pos (by omega)]
  exact (Tag.Head.issued original_live h).command i l

theorem start (h j k : Bool) :
    Held (frame (view (raw h j k) 4290) 6) (link (link rest)) (dest (decoded h j k)) := by
  have ok : (Opcode.key h::trail).all guard=true := by
    rw [List.all_cons,Opcode.key_safe,Opcode.spins.2]
    rfl
  have high : Rule30.Packet.Has (view (raw h j k) 4290) 0 53 (payload j k) := by
    intro i _
    rw [view,raw,if_neg (by omega),show ((4290+((0:Int)+↑i))-4290).toNat=i by omega]
  exact route ok ⟨west _ _ _,high⟩ (verified h j k)

def Entry (x : Row) (i : Value) :=
  Held (frame (view x 4290) 6) (link (link rest)) (dest i)

theorem second {x : Row} {i : Value} (g : Entry x i) :
    Commands.Slot (run x 1027) 3815 (link rest) (rotate i) := by
  have t := Held.step (a:=linkCode) (y:=Opcode.block (link rest)) g
  rw [link_cost,link_act] at t
  have a := (Opcode.prepare (y:=link rest) t).active
  have e (w : Row) :
      Opcode.edge (frame (frame (frame (view w 4290) 6) 54) 18)=
        view (run w 1027) (3815+1) := by
    have u (r : Row) : Opcode.edge r=frame r 1 := by
      funext z
      rw [Opcode.edge,view,frame]
      congr 1 <;> omega
    rw [u,←Recurrent.frame_add,←Recurrent.frame_add,←Recurrent.frame_add]
    funext z
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e] at a

theorem third {x : Row} {i : Value} (g : Entry x i) :
    Commands.Slot (run x 2054) 3341 rest (rotate (rotate i)) := by
  have t := nextSlot (y:=rest) (second g)
  rwa [←run_add] at t

theorem admission {x : Row} {i : Value} (g : Entry x i) :
    InA (run x 3081) i Tag.issue (Station.deck (stream rules) 1) false := by
  have t := arrive (i:=i) (o:=Tag.issue)
    (y:=Station.deck (stream rules) 1) (third g)
  rwa [←run_add] at t

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
