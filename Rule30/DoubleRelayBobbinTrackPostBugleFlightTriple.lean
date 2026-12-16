import Rule30.DoubleRelayBobbinTrackPostBugleFlightCarrier

/-! A recurring triple of literal highs at −884. The same three
samples are incompatible with a continuing courier. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)

variable {x y : Row} {k n t : Nat} {a b v : Bool} {i : Nibble}

theorem samples (h : Armed x (issue 5 (issue 1 (issue 0 (issue 4 y)))) i) :
    marker x 0 := by
  have z := Beacon.hears (r:=reader) (n:=Apex.distance 5)
    (y:=Apex.supply (carry 5 (issue 1 (issue 0 (issue 4 y)))))
    (t:=0) h (Apex.far 5) (by omega)
  rw [Fixed.tone,if_neg (by omega)] at z
  have w := returned (returned (returned h))
  rw [←run_add,←run_add,
    show Apex.period 5+(Apex.period 1+Apex.period 0)=50592 from rfl] at w
  have r (s : Nat) (p : s=13768 ∨ s=13769) : run x (50592+s) (-884)=true := by
    have e := Beacon.hears (r:=reader) (n:=Apex.distance 4) (y:=Apex.supply (carry 4 y))
      (t:=s) w (Apex.far 4) (by unfold Apex.distance;omega)
    rw [Fixed.tone,if_neg (by omega),←run_add] at e
    exact e.trans (by rcases p with rfl|rfl <;> decide +kernel)
  exact ⟨z.trans (by decide +kernel),r 13768 (Or.inl rfl),r 13769 (Or.inr rfl)⟩

theorem recurring (h : gate x (Bugle.tape steady 0) v) (n : Nat) :
    marker x (138628*n+482) := by
  have h' := start (y:=path (steady n) (Bugle.tape steady (n+1))) (send (execute h n))
  rw [steadyTime,←run_add] at h'
  let y := endTurn false false (Bugle.tape steady (n+1))
  have e := samples (y:=y) h'
  rw [marker,←run_add,←run_add,←run_add,Nat.add_zero,Nat.zero_add,Nat.zero_add] at e
  exact e

theorem tone (h : gate x (Bugle.tape steady 0) v) (dense : Bool) (t : Nat) :
    found true dense x t ↔ v=true ∧ ∃n,t=138628*n+53183 := by
  rw [announces (f:=fun _=>0) h]
  exact and_congr_right fun _ => exists_congr fun n => by
    change (t=Bugle.time steady n+53183) ↔ _
    rw [steadyTime]

theorem shifted (x : Row) (m t : Nat) : marker x (m+t) ↔ marker (run x m) t := by
  simp only [marker,←run_add,Nat.add_assoc]

theorem located (g : Launch x k a b) (l : 0<k) (dense : Bool) (t : Nat) :
    report dense x t ↔ (a && b)=true ∧ ∃n,t=64360*k+138628*n+482 := by
  have h := receipt g l
  constructor
  · rintro ⟨u,v⟩
    have z : 64360*k<t+138146 := Nat.lt_of_not_ge (fun w => tooEarly g w u)
    rw [show t+191329=64360*k+(t+191329-64360*k) by omega,Beacon.shift,tone h] at v
    obtain ⟨f,n,e⟩ := v
    cases n with
    | zero => omega
    | succ n => exact ⟨f,n,by omega⟩
  rintro ⟨f,n,rfl⟩
  have y := recurring h n
  refine ⟨?_,?_⟩
  · rw [Nat.add_assoc,shifted];exact y
  rw [show 64360*k+138628*n+482+191329=64360*k+(138628*(n+1)+53183) by omega,
    Beacon.shift,tone h]
  exact ⟨f,n+1,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
