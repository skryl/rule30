import Rule30.TagRelayApexChart
import Rule30.TagRelayApexTurn
import Rule30.TagRelayApexReceiver
import Rule30.HiddenTileHollySixteenRun

/-! The original phase alphabet returns to the original sites.
All distances beyond 1,291 that differ by a multiple of seven
allow the excess displacement to be spent on extra spins. -/
namespace Rule30.TagRelay.Apex
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Fir (view)

structure Finish where
  state : Nibble → Nibble
  west : Row → Row
  land : ∀{x y : Row} {i : Nibble}, LeftEq x (west y) → Has x 0 38 (message i) →
    Ready (view (run x 260) (-109)) y (state i)
  agrees : ∀{y z : Row} {n : Nat}, (∀j : Int,-↑n≤j → j<0 → y j=z j) →
    ∀j : Int,-↑(369+n:Nat)≤j → j<0 → west y j=west z j

def home : Finish := ⟨arrive,supply,landed,supply_agrees⟩

def carry := Home.Sixteen.build
def Finish.issue (f : Finish) (k : Nat) (y : Row) :=
  route reader (distance k) (f.west (carry k y))

def issue (k : Nat) (y : Row) := route reader (distance k) (supply (carry k y))

variable {x y : Row} {i : Nibble} {n k : Nat}

theorem readerAligned : reader.Align := by unfold Receiver.Align;decide +kernel

theorem far (k : Nat) : 148≤distance k := by unfold distance;omega

theorem message_at (g : Ready x (route reader n y) i) (l : 148≤n) :
    LeftEq (view (run x (3522+10*n)) (↑n-1182)) y ∧
    Has (view (run x (3522+10*n)) (↑n-1182)) 0 38 (message i) := by
  have p := received g l readerAligned quiet (recognized i)
  have a : reader.width=1661 := rfl
  have b : reader.ticks=1360 := rfl
  rwa [a,b,show 2162+10*n+1360=3522+10*n by omega,
    show (n:Int)-881-↑(1661:Nat)+↑(1360:Nat)=↑n-1182 by omega] at p

theorem Finish.arrived (f : Finish) (g : Ready x (route reader n (f.west y)) i)
    (l : 148≤n) : Ready (view (run x (3782+10*n)) (↑n-1291)) y (f.state i) := by
  have v := message_at g l
  have w := f.land v.1 v.2
  have e : view (run (view (run x (3522+10*n)) (↑n-1182)) 260) (-109)=
      view (run x (3782+10*n)) (↑n-1291) := by
    funext j
    rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at w

theorem Finish.returned (f : Finish) (g : Ready x (f.issue k y) i) :
    Ready (run x (period k)) y (phase (f.state i) k) := by
  have h := f.arrived (y:=carry k y) g (far k)
  have c := Home.Sixteen.Ready.after (k:=k) (y:=y) h
  have e : Home.Sixteen.orbit
      (view (run x (3782+10*distance k)) (↑(distance k)-1291)) k=run x (period k) := by
    funext j
    rw [Home.Sixteen.orbit,Fir.view_run,←run_add,view,view,distance,period]
    congr 1 <;> omega
  rwa [e] at c

theorem turn_phase (k : Nat) (i : Nibble) : turn k i=phase (arrive i) k := by
  induction k with
  | zero => exact turn_zero i
  | succ k ih =>
    rw [phase,←ih,Home.Sixteen.next]
    apply Fin.ext
    change ((arrive i).val+(k+1))%16=(((arrive i).val+k)%16+1)%16
    omega

theorem returned (g : Ready x (issue k y) i) :
    Ready (run x (period k)) y (turn k i) := by
  rw [turn_phase]
  exact home.returned (k:=k) (y:=y) g

theorem fixed (g : Ready x (issue 0 y) i) :
    Ready (run x 16692) y (arrive i) := by
  have b := returned g
  rwa [turn_zero] at b

end Rule30.TagRelay.Apex
