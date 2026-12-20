import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPrime

/-!
Two literal bits remain independent of the supplied eastern program.
After one tick the entire eastern computation is present, with a
newly generated NOR at the western gate. No input-dependent repair
or restart is used.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1600000
set_option maxRecDepth 4900

def attach (z w : Row) (e : Int) (x y : Bool) := load (rolled z e) w x y

variable {z w : Row} {e : Int} {n : Nat} {v x y : Bool}

theorem agree (h : Pulse.Blank z e) (l : 201≤e) (w : Row) (x y : Bool) :
    Agree (frame (attach z w e x y) 1) (dress z) 9 := by
  rw [←rewound h l]
  apply Agree.front
  intro i r
  rw [attach,load,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem western (h : Pulse.Blank z e) (l : 201≤e) (w : Row) (x y : Bool) :
    Has (frame (attach z w e x y) 1) 4 5 (4*(result x y).toNat+8*(!y).toNat+16*(!x).toNat) := by
  have g := launch (rolled z e) w x y
  have f : Has (frame (attach z w e x y) 1) 4 2 0 := by
    intro i t
    rw [frame,attach,g.west _ (by omega)]
    have r := Contact.packed w (125+i) (by omega)
    rw [show (-120:Int)+↑(125+i:Nat)=4+↑i+↑(1:Nat) by omega] at r
    rw [r]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
  have a : frame (attach z w e x y) 1 7=(!y) := by
    change localRule y x (rolled z e 9)=(!y)
    rw [firstHigh h l]
    cases x <;> cases y <;> rfl
  have b : frame (attach z w e x y) 1 8=(!x) := by
    change localRule x (rolled z e 9) (rolled z e 10)=(!x)
    rw [firstHigh h l]
    cases x <;> rfl
  have t : Has (frame (attach z w e x y) 1) 6 3
      ((result x y).toNat+2*(!y).toNat+4*(!x).toNat) := by
    intro i r
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · erw [frame,attach,g.data]
      cases x <;> cases y <;> rfl
    · erw [a];cases x <;> cases y <;> rfl
    erw [b];cases x <;> cases y <;> rfl
  have u := f.append (m:=3) (b:=((result x y).toNat+2*(!y).toNat+4*(!x).toNat)) t
  cases x <;> cases y <;> exact u

theorem entry (h : Pulse.Blank z e) (l : 201≤e) (w : Row) (x y : Bool)
    (p : Pending z 201 (charge n v) true) :
    Input (frame (attach z w e x y) 1) x y (result x y) n v := by
  have a := agree h l w x y
  refine ⟨?_,(clock p).east (fun _ r=>a _ (by omega))⟩
  have u : Has (frame (attach z w e x y) 1) 9 192 upper := by
    intro i r
    rw [a _ (by omega),dress,if_pos (by omega),show ((9:Int)+↑i-9).toNat=i by omega]
  have d := (western h l w x y).append (m:=192) (b:=upper) u
  cases x <;> cases y <;> exact d

theorem active (h : Pulse.Blank z e) (l : 201≤e) (w : Row) (x y : Bool)
    (p : Pending z 201 (charge n v) true) :
    Control (attach z w e x y) w 1 n v x y (result x y) := by
  refine deliver ?_ (launch _ _ _ _)
  rw [show view (Rule30.run (attach z w e x y) 1) 1=frame (attach z w e x y) 1 by
    funext i;rw [view,frame,Int.add_comm,Int.natCast_one]]
  exact entry h l w x y p

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
