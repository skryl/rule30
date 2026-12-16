import Rule30.TrackChimeCourierPort
import Rule30.TagRelayApexBeaconStream
import Rule30.TagRelayApexPeriod

/-! A finite westward itinerary can end on a stationary receiver.
The high input repeatedly visits phase five, the low input never does.
The complete sensor theorem here begins after the landing. -/
namespace Rule30.TrackChime.Courier.Sink
open TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Fir (view)
open Beacon (found)
set_option Elab.async false
set_option maxHeartbeats 1200000

def program : Stream.Program := fun _ => command 4
def west := Gate.target (Stream.tape program 0)
def Launch (x : Row) (k : Nat) (b : Bool) := Port (source x 0 k) (prepare 391 k west) b
def arrival (k : Nat) := 73400320*k+482

def state (b : Bool) (j : Nat) : Nibble :=
  if b then [4,1,5,15][j%4]! else [10,13,2,14,3][j%5]!

variable {x : Row} {k : Nat} {b : Bool}

theorem landed (g : Launch x k b) :
    Ready (run x (arrival k)) (Stream.tape program 0) (Gate.branch b) := by
  have a := restored (x:=x) (t:=0) (k:=k) (y:=west) g
  rw [Nat.zero_add] at a
  have q := approach (y:=Stream.tape program 0) a
  have e : view (run (receive x (73400320*k)) 482) (-160)=run x (arrival k) := by
    funext j
    rw [receive,HiddenTile.Fir.view_run,←run_add,view,view,arrival]
    congr 1;omega
  rwa [e] at q

theorem moveState (b : Bool) (n : Nat) : turn 4 (state b n)=state b (n+1) := by
  have z : ∀v : Bool,∀m : Fin 20,turn 4 (state v m.val)=state v (m.val+1) := by decide +kernel
  have a := z b ⟨n%20,by omega⟩
  dsimp only at a
  unfold state at a ⊢
  rwa [show n%20%4=n%4 by omega,show (n%20+1)%4=(n+1)%4 by omega,
    show n%20%5=n%5 by omega,show (n%20+1)%5=(n+1)%5 by omega] at a

theorem clock (b : Bool) (n : Nat) :
    Stream.clock program n=17036*n ∧ Stream.state program (Gate.branch b) n=state b n := by
  induction n with
  | zero => cases b <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Stream.clock,Stream.state,Nat.mul_succ,ih.1,ih.2]
    exact ⟨rfl,moveState b n⟩

theorem regular : Beacon.regular false program := fun _ => Beacon.basic (k:=4) (by decide)

theorem atSensor (g : Launch x k b) (j t : Nat) (l : t≤14032) :
    run x (arrival k+17036*j+t) sensor=Fixed.tone (state b j) t := by
  have c := Stream.resume (landed g) j
  rw [(clock b j).1,(clock b j).2] at c
  have z : Ready (run (run x (arrival k)) (17036*j))
      (issue 4 (Stream.tape program (j+1))) (state b j) :=
    ⟨c.base.trans (Stream.installed program j),c.word⟩
  rw [run_add,run_add]
  exact Beacon.hears (r:=reader) (n:=distance 4)
    (y:=supply (carry 4 (Stream.tape program (j+1)))) z (far 4) l

theorem hits (b : Bool) (n : Nat) : state b n=5 ↔ b=true ∧ n%4=2 := by
  have z : ∀v : Bool,∀m : Fin 20,state v m.val=5 ↔ v=true ∧ m.val%4=2 := by decide +kernel
  have a := z b ⟨n%20,by omega⟩
  dsimp only at a
  unfold state at a ⊢
  rwa [show n%20%4=n%4 by omega,show n%20%5=n%5 by omega] at a

theorem seen (g : Launch x k b) (dense : Bool) (u : Nat) :
    found false dense x (arrival k+u) ↔ b=true ∧ ∃n,u=36181+68144*n := by
  rw [Beacon.shift,Beacon.stream (landed g) regular]
  simp only [(clock b _).1,(clock b _).2,hits]
  constructor
  · rintro ⟨n,h,l,v⟩
    exact ⟨l,n/4,by omega⟩
  rintro ⟨l,n,h⟩
  exact ⟨4*n+2,by omega,l,by omega⟩

end Rule30.TrackChime.Courier.Sink
