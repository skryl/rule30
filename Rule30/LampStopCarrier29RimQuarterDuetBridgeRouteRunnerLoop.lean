import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerForm

/-! No horizon on the live header. After a finite input
the same periodic rule stock keeps charging and rewriting on
the original orbit. The stored delay never resets. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)
open Tile.Board (ordinary)

/-- The counter and the sensor are finite. The rays beyond the sensor
are supplied directly by the instruction stream. -/
def seed (a : Bool) (w : List Bool) (s : RingScan.Tape) : Row := fun i =>
  if i≤ -2 then Rec.concat (sensor a).testBit 2075 s (-i-2).toNat
  else Carrier29.board true w (i-↑(715*w.length:Nat))

variable {w : List Bool} {v : RingScan.Tape} {j r m : Nat}

theorem seedWest (a : Bool) (w : List Bool) (s : RingScan.Tape) :
    Strip (seed a w s) 2 2075 (sensor a) ∧ West (seed a w s) 2077=s := by
  apply cut
  funext i
  change seed _ _ _ (-↑(2+i:Nat))=_
  rw [seed,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]

theorem seedEast (a : Bool) (w : List Bool) (s : RingScan.Tape) (i : Int) (e : -1≤i) :
    seed a w s i=Tile.Board.seed ordinary w true i := by
  rw [seed,Tile.Board.seed,if_neg (by omega),if_neg (by omega)]

theorem right (a : Bool) (s : RingScan.Tape)
    (l : w.length=203*m) (i : Int) (e : 19+↑(715*w.length:Nat)≤i) :
    seed a w s i=Wall.eastern 0 i :=
  (seedEast _ _ _ i (by omega)).trans (Tile.Board.right ordinary true l i e)

theorem start (a : Bool) (s : RingScan.Tape) (l : w.length=203*m) :
    Pair.Signal (seed a w s) 2077 9 (1470+29*(3416*m+w.count true)) (some a) := by
  have f := Meter.same (Tile.Board.active ordinary l) (seedEast a w s)
  have c := (seedWest a w s).1
  have u := active (by decide) f c
  have e := (sense a).carries c (t:=6) (fun i h => f.prior i (by omega))
  have y := Pilot.compose 9 6 15 e (by decide) u.live
  rw [show 6+(1464+29*(3416*m+w.count true))=1470+29*(3416*m+w.count true) by omega] at y
  exact y

theorem endless (g : Form) (v : RingScan.Tape) (a : Bool) (l : w.length=203*m) (j : Nat) :
    Pair.Signal (seed a w (g.stock v)) (2077+g.width*j) 9
      (1470+29*(3416*m+w.count true)+g.delay v a j) (some (bit v a j)) := by
  apply runLane (s:=drop (g.stock v) (g.width*j)) (by decide) (start _ _ l)
  rw [(seedWest a w _).2,Form.lane]
  funext k
  rw [Rec.concat]
  split
  · rfl
  simp only [drop];congr 1;omega

theorem left (g : Form) (a : Bool) (w : List Bool)
    (h : ∀k≥r,v k=true) (i : Int) (e : i≤ -2077-↑(g.width*r)) :
    seed a w (g.stock v) i=g.stock ordinary (-i-2077).toNat := by
  have u := congrFun (seedWest a w (g.stock v)).2 (-i-2077).toNat
  change seed _ _ _ (-↑(2077+(-i-2077).toNat:Nat))=_ at u
  rw [show (-↑(2077+(-i-2077).toNat:Nat):Int)=i by omega] at u
  rw [u,Form.stock,Form.stock,h _ ((Nat.le_div_iff_mul_le g.pos).2 (by rw [Nat.mul_comm];omega))]
  rfl

theorem periodic (g : Form) (i : Nat) :
    g.stock ordinary (i+g.width)=g.stock ordinary i := by
  simp only [Form.stock,ordinary,Nat.add_mod_right]

theorem alternate {a : Bool} (h : ∀k≥r,v k=true) (l : r≤j) :
    bit v a (j+2)=bit v a j ∧ total v a (j+2)=total v a j+1 := by
  rw [total,total,bit,bit,h (j+1) (by omega),h _ l]
  cases bit v a j <;> simp [Logic.output]

theorem drift (g : Form) (a : Bool) (h : ∀k≥r,v k=true) (l : r≤j) (u : Nat) :
    bit v a (j+2*u)=bit v a j ∧ g.delay v a (j+2*u)=g.delay v a j+(2*g.base+g.delta)*u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have c := alternate (a:=a) h (j:=j+2*u) (by omega)
    rw [show j+2*(u+1)=j+2*u+2 by omega,c.1,ih.1]
    refine ⟨rfl,?_⟩
    unfold Form.delay at ih ⊢
    rw [c.2,Nat.mul_add g.base,Nat.mul_add g.delta,Nat.mul_succ (2*g.base+g.delta),
      Nat.mul_one,Nat.mul_comm g.base 2]
    omega

/-- The first departure at every cut physically contains the current
computed state. The two arguments to this result are stream data
and the initial header, with no precomputed history in the seed. -/
theorem contact (v : RingScan.Tape) (a : Bool) (l : w.length=203*m) (j : Nat) :
    let x := seed a w (small.stock v)
    let n := 2077+3251*j
    let t := 1470+29*(3416*m+w.count true)+(2407*j+58*total v a j)
    (∀i<t,trit x n i=Carrier29.clock (9+i)) ∧ trit x n t≠Carrier29.clock (9+t) ∧
      run x t (1-↑n+↑t)=(!bit v a j) := by
  have h := endless small v a l j
  exact ⟨h.prior,h.contact.2,h.contact.1⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
