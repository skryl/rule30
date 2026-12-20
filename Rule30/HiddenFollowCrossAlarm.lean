import Rule30.HiddenFollowCrossInput
import Rule30.GridRevisitPhaseWheelAlarm

/-!
Both results drive the four-state circuit and the same stationary
all-time detector. With zero revolutions this fires precisely when
both the computed timing bit E and the later computed bit d are off.
There is no run-time choice of probe date, location or alignment.
-/
namespace Rule30.HiddenFollow.Phase.Cross
open HiddenTile
open HiddenTile.Fir (view view_run)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter
open Unary (Op)
open Ruler (frame)

def clock (n m : Nat) := 2647*m+6106+time n
def position (n m : Nat) := Wheel.origin (clock n m) m
def start (n m : Nat) := anchor (position n m) n
def board (a b c : Bool) (u : List Op) (m : Nat) :=
  install (position u.length m) (Wheel.receiver (clock u.length m) m) a b c u

variable (a b c : Bool) (u : List Op) (m : Nat)

theorem inputs :
    let z := board a b c u m
    let k := start u.length m
    z (k+13)=a ∧ z (k-133)=b ∧ z (k-400)=c ∧
    run z 155 k=(a || b) ∧ run z 375 k=(run z 155 k && c) ∧
    run z 1909 (k-503)=(!run z 375 k) := by
  let n := u.length
  let j := position n m
  have v := loaded (view (prepare j n (Wheel.receiver (clock n m) m)) (anchor j n)) a b c u
  rw [←view_install] at v
  obtain ⟨h,r⟩ := v
  obtain ⟨w,y,l⟩ := Loop.Refire.Station.inputs (Bridge.upper h)
  obtain ⟨g,t⟩ := Loop.Refire.Station.station (Bridge.upper h)
  have d := r.raw (Bridge.launch h)
  have q : ∀e, Tap.value (Bridge.enter e)=(!e) ∧
      1409+12*e.toNat+Tally.mark (Bridge.enter e)=1909 := by decide
  rw [(q _).1,(q _).2,frame] at d
  simp only [view_run,view,Int.add_zero] at w y l g t d
  dsimp only
  refine ⟨w,y,l,g,t,?_⟩
  rw [show run (board a b c u m) 375 (start u.length m)=((a || b) && c) by rw [g] at t;exact t]
  exact d

theorem second_raw (j : Int) (w : Row) :
    let z := install j w a b c u
    let e := (a || b) && c
    run z (2780+3742*u.length+34*e.toNat) (j+136+34*↑e.toNat)=eval e u := by
  obtain ⟨h,r⟩ := loaded (view (prepare j u.length w) (anchor j u.length)) a b c u
  have z := (second r (Bridge.launch h)).1.raw
  have v : ∀ e, (!Tap.value (Bridge.enter e))=e ∧
      1409+12*e.toNat+Tally.mark (Bridge.enter e)=1909 := by decide
  rw [(v _).1,(v _).2,←view_install,frame,view_run,view] at z
  rw [show anchor j u.length+(-1737-2388-4983*↑u.length+519+
     ↑(1909+871+3742*u.length+34*((a || b) && c).toNat:Nat))=
      j+136+34*↑((a || b) && c).toNat by unfold anchor;omega] at z
  exact z

theorem alarm (s : Nat) :
    let e := (a || b) && c
    let d := eval e u
    detector.fires (run (board a b c u m) s) ↔
      s=Dock.date (clock u.length m) ∧ (2*e.toNat+(!d).toNat+m)%4=1 := by
  obtain ⟨h,w⟩ := deliver (position u.length m) (Wheel.receiver (clock u.length m) m) a b c u
  dsimp only
  rw [board,Wheel.detect (D:=clock u.length m) (n:=m) rfl h w s,Wheel.advance,
    Fin.ext_iff]
  simp only [(bits _ _).2.2]
  rfl

theorem raw :
    let e := (a || b) && c
    let d := eval e u
    let D := clock u.length m
    run (board a b c u m) (time u.length+(2647*m+1393)) (Dock.port D+1542)=
      decide ((2*e.toNat+(!d).toNat+m)%4=1) := by
  obtain ⟨h,w⟩ := deliver (position u.length m) (Wheel.receiver (clock u.length m) m) a b c u
  dsimp only
  rw [board,run_add,(Wheel.reports h w).1,Wheel.signal,Wheel.advance]
  simp only [Fin.ext_iff,(bits _ _).2.2]
  rfl

theorem nor (s : Nat) :
    let e := (a || b) && c
    detector.fires (run (board a b c u 0) s) ↔
      s=Dock.date (clock u.length 0) ∧ e=false ∧ eval e u=false := by
  have t := alarm a b c u 0 s
  dsimp only at t ⊢
  rw [t]
  exact (and_congr_right fun _ =>
    (by decide : ∀e d : Bool, (2*e.toNat+(!d).toNat+0)%4=1 ↔ e=false ∧ d=false) _ _)

set_option exponentiation.threshold 1800 in
theorem exterior :
    let D := clock u.length m
    Restart.Past (board a b c u m) (Wheel.limit D m-4*↑(time u.length)) ∧
    ∀ i,start u.length m+44≤i → board a b c u m i=false := by
  let D := clock u.length m
  let j := position u.length m
  have bnd : Wheel.limit D m≤j := by
    unfold j position Wheel.limit Wheel.origin Restart.base Dock.port Turn.origin Turn.port Buffer.center
    omega
  unfold D j at bnd
  constructor
  · intro i l
    rw [board,west _ _ _ _ _ _ _ (by omega)]
    exact (Wheel.exterior D m).underneath bnd _ _ i l
  intro i l
  have v : 44≤ -anchor (position u.length m) u.length+i := by unfold start at l;omega
  rw [board,install,view,wire,Tally.untouched _ _ _ _ _ (.inr (by omega)),
    Bridge.source,if_pos (by omega)]
  have g := Nat.mod_eq_of_lt (Bridge.size a b c)
  rw [←g,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

end Rule30.HiddenFollow.Phase.Cross
