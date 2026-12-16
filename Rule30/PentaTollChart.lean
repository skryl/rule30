import Rule30.PentaTollLiteral

/-! A readout at exactly five ticks of a selected command
exposes any bit of a four-way table while retaining the
identity of both operands for the next readout. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held Device)
open Packet Plan.Packed
set_option Elab.async false

abbrev Pair := Bool × Bool
abbrev Label := Pair → Five.State
abbrev Mask := Fin 16
def index (p : Pair) := 2*p.1.toNat+p.2.toNat
def get (m : Mask) (p : Pair) := m.val.testBit (index p)
def first (p : Pair) := Five.act p.2 (Binary.state p.1)
def key (m : Mask) : Five.Maps.Key := [0,0,0,5,0,5,5,2,0,5,5,2,5,2,2,2][m.val]!
def order (m : Mask) : List Five.State := [
  [0,1,3,4],[2,0,1,3],[0,2,1,3],[3,4,0,1],
  [0,1,2,3],[3,0,4,1],[0,3,4,1],[0,1,3,2],
  [0,1,3,2],[3,0,1,4],[0,3,1,4],[0,1,2,3],
  [0,1,3,4],[0,2,1,3],[2,0,1,3],[0,1,3,4]][m.val]!
def pre (m : Mask) (p : Pair) := (order m)[index p]!
def post (m : Mask) (p : Pair) := Five.Maps.applyKey (key m) (pre m p)
def decode (a : Label) (s : Five.State) : Pair :=
  if s=a (false,false) then (false,false)
  else if s=a (false,true) then (false,true)
  else if s=a (true,false) then (true,false)
  else (true,true)
def Valid (a : Label) := ∀p,decode a (a p)=p
def code (m : Mask) := Five.Maps.first (key m)
def raw (m : Mask) (p : Pair) := join 1 19 (code m) (Five.packet (pre m p))

theorem initial : Valid first := by
  rintro ⟨_|_,_|_⟩ <;> decide

theorem continued (m : Mask) : Valid (post m) := by
  rintro ⟨_|_,_|_⟩ <;> decide +revert +kernel

theorem test (m : Mask) (p : Pair) :
    (evolve (raw m p) 5).testBit 15=get m p := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +revert +kernel

theorem shows {x y : Row} {m : Mask} {p : Pair}
    (h : (Device.key (key m)).Live x y (pre m p)) : run x 5 1=get m p := by
  have a := Five.Maps.safe (key m)
  rw [Five.Maps.codes,List.all_cons,Bool.and_eq_true] at a
  have g := Routing.Op.readied (y:=Dense.load [140453] y) (Dense.shielded a.1) h.base
  have w : Has x (-19) 19 (code m) := g.1
  have b : Has x (-19+↑(19:Nat)) 8 (Five.packet (pre m p)) := h.data
  have r := (w.append b).after (m:=16) 5 (by decide)
  exact (r 15 (by decide)).symm.trans (test m p)

end Rule30.Penta.Toll.Chart
