import Rule30.LampStopBorrowToggleContactOctetFieldRollOutput
import Rule30.HiddenTileRestartInverse

/-!
A fixed stationary detector for the final arithmetic result.
Its ten observed cells are 0, 12 through 19 and 32. The public
delay and gate select a common western preparation. Neither actual
input is used by the preparation. For the sole nonfiring input
the terminal high completes a permanent alternating wall.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8500

open HiddenTile.Restart (under realized Bar Past)
open HiddenTile (Strip)

def shift (v : Row) (s : Int) : Row := fun i=>v (i+s)
def fires (v : Row) := v 0=false ∧ Marker v 3
def rang (v : Row) := ∃t,fires (Rule30.run v t)

def reference (c : Bool) := board (fun _=>true) false true c c
def drive (c : Bool) (t : Nat) :=
  let u := frame (reference c) t
  (u (-3)).toNat + 2*(u (-2)).toNat
def wall : Row := fun i=>decide (i%2=0)
def anchor (c : Bool) (k : Nat) : Int := ↑(date c k)-3
def west (c : Bool) (k : Nat) : Row := fun i=>
  if i< -3 then under (drive c) 0 (date c k) wall (i-anchor c k) else true
def origin (c : Bool) (k : Nat) (x y : Bool) := board (west c k) false true x y
def station (c : Bool) (k : Nat) (x y : Bool) := shift (origin c k x y) (anchor c k)

variable {c x y : Bool} {k t : Nat}

theorem prepared (c : Bool) (k : Nat) : Prepared (west c k) := ⟨rfl,rfl,rfl⟩

theorem transport (v : Row) (a : Int) (t : Nat) :
    Rule30.run (shift v a) t=shift (frame v t) (a-↑t) := by
  have m : Rule30.run (shift v a) t=shift (Rule30.run v t) a := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      rw [Rule30.run,ih,Rule30.step,shift,shift,shift,shift,Rule30.run,Rule30.step,
        show i-1+a=i+a-1 by omega,show i+1+a=i+a+1 by omega]
  rw [m]
  funext i
  rw [shift,shift,frame,show i+(a-↑t)+↑t=i+a by omega]

theorem shifted (v : Row) (a : Int) :
    fires (shift v a) ↔ v a=false ∧ Marker v (a+3) := by
  have eq : Marker (shift v a) 3 ↔ Marker v (a+3) := by
    unfold Marker Has
    simp only [shift,show 29+3+a=29+(a+3) by omega,
      show ∀i:Nat,9+3+↑i+a=9+(a+3)+↑i from fun _=>by omega]
  rw [fires,eq,shift,Int.zero_add]

theorem seeing (c x y : Bool) (k t : Nat) :
    fires (Rule30.run (station c k x y) t) ↔
      let v := frame (origin c k x y) t
      v (anchor c k-↑t)=false ∧ Marker v (↑(date c k)-↑t) := by
  rw [station,transport,shifted,show anchor c k-↑t+3=↑(date c k)-↑t by
    unfold anchor;omega]

theorem prior (l : t<date c k) : ¬fires (Rule30.run (station c k x y) t) := by
  intro h
  exact early (west c k) false x y (by unfold count;omega) l
    ((seeing c x y k t).mp h).2

theorem arrived (c x y : Bool) (k : Nat) :
    fires (Rule30.run (station c k x y) (date c k)) ↔ pick c x y=false := by
  rw [seeing]
  dsimp only
  rw [show anchor c k-↑(date c k)= -3 by unfold anchor;omega,
    Int.sub_self,origin,report (prepared c k)]
  exact and_iff_left (contact _ _ _ _ _)

private theorem old (c : Bool) (k t : Nat) (i : Int) (l : -3≤i) :
    frame (origin c k c c) t i=frame (reference c) t i := by
  apply Ruler.same (a:= -3) _ t i l
  intro j g
  simp only [origin,reference,board,west,if_neg (show ¬j< -3 by omega)]

private theorem forecast (c : Bool) (k t : Nat) :
    Strip (frame (station c k c c) t) (-↑(date c k)) 2 (drive c t) := by
  intro i l
  rw [frame,station,transport,shift,show -↑(date c k)+↑i+↑t+(anchor c k-↑t)= -3+↑i by
    unfold anchor;omega,old _ _ _ _ (by omega),drive]
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem earlier (c x y : Bool) (k : Nat) (i : Int) (l : i< -↑(date c k)) :
    station c k x y i=under (drive c) 0 (date c k) wall i := by
  rw [station,shift,origin,board,if_pos (by unfold anchor;omega),west,
    if_pos (by unfold anchor;omega),Int.add_sub_cancel]

theorem sealed (c : Bool) (k : Nat) :
    Past (Rule30.run (station c k c c) (date c k)) 1 := by
  intro i l
  by_cases a : i=0
  · rw [a,station,transport,shift,Int.zero_add,
      show anchor c k-↑(date c k)= -3 by unfold anchor;omega,origin,report (prepared c k)]
    cases c <;> rfl
  have e := realized (t:=0) (j:=0) (d:=date c k) (x:=station c k c c)
    (c:=drive c) (y:=wall)
    (fun r e=>earlier c c c k r (by omega)) (fun r _=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact forecast c k r) i (by omega)
  rw [Nat.zero_add] at e
  exact e

private theorem blocked (v : Row) (a t : Nat) (p : Past (Rule30.run v a) 1)
    (l : a≤t) : ¬fires (Rule30.run v t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Bar (Rule30.run v a) 0 (-↑s) 0 := fun i _ q=>p i (by omega)
  have z : Rule30.run v (a+s) 0=true := by
    rw [run_add]
    have g := b.move (by decide) s 0 (by omega) (by omega)
    rw [Nat.zero_add] at g
    exact g
  intro h
  have e := h.1
  rw [z] at e
  contradiction

theorem quiet (c : Bool) (k t : Nat) :
    ¬fires (Rule30.run (station c k c c) t) := by
  by_cases l : t<date c k
  · exact prior l
  exact blocked _ _ t (sealed c k) (Nat.le_of_not_lt l)

theorem detects (c x y : Bool) (k : Nat) :
    rang (station c k x y) ↔ pick c x y=false := by
  constructor
  · rintro ⟨t,g⟩
    by_cases l : x=c ∧ y=c
    · rw [l.1,l.2] at g;exact False.elim (quiet _ _ _ g)
    exact (by decide : ∀c x y : Bool, ¬(x=c ∧ y=c) → pick c x y=false) c x y l
  exact fun h=>⟨date c k,(arrived c x y k).mpr h⟩

theorem either (x y : Bool) (k : Nat) :
    (rang (station false k x y) ↔ (x || y)=true) ∧
    (rang (station true k x y) ↔ (x && y)=false) := by
  rw [detects,detects]
  cases x <;> cases y <;> decide

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
