import Rule30.DoubleRelayBobbinTrackPostBugleStockCarrier

/-! Every guarded marker corresponds to a real updated gate.
Appending a final KEEP lets the detector include the last result. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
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
open Flight (marker report)

def slot (k n : Nat) := 64360*k+138628*n+482
def tap (k n : Nat) := 64360*k+138628*(n+1)
def held (s : List Bool) := s++[false]

variable {x : Row} {k n : Nat} {s : List Bool} {a b : Bool}

theorem scheduled (g : Launch x k s a b) (l : 0<k) (dense : Bool) (t : Nat) :
    report dense x t ↔ ∃n,n+1<s.length ∧ accum s (a && b) (n+1)=true ∧ t=slot k n := by
  have h := receipt g l
  have u : clocks k s≤100 := (Selvedge.padding _).1
  constructor
  · rintro ⟨m,v⟩
    have z : 64360*k<t+138146 := Nat.lt_of_not_ge fun w => guard g w m
    rw [show t+191329=64360*k+(t+191329-64360*k) by omega,Beacon.shift,detected h u] at v
    obtain ⟨n,p,q,e⟩ := v
    cases n with
    | zero => omega
    | succ n => exact ⟨n,p,q,by unfold slot;omega⟩
  rintro ⟨n,p,q,rfl⟩
  unfold slot
  constructor
  · rw [Nat.add_assoc,Flight.shifted]
    exact mark h (n:=n) (by omega)
  rw [show 64360*k+138628*n+482+191329=64360*k+(138628*(n+1)+53183) by omega,Beacon.shift,
    detected h u]
  exact ⟨n+1,p,q,rfl⟩

theorem size (s : List Bool) : (held s).length=s.length+1 := by simp [held]

theorem exactReport (g : Launch x k (held s) a b) (l : 0<k) (dense : Bool) (t : Nat) :
    report dense x t ↔ ∃n<s.length,accum s (a && b) (n+1)=true ∧ t=slot k n := by
  rw [scheduled g l]
  apply exists_congr
  intro n
  rw [size,Nat.add_lt_add_iff_right]
  apply and_congr_right
  intro u
  rw [accum,held,List.take_append_of_le_length u,accum]

theorem gateBit (g : Launch x k (held s) a b) (l : 0<k) (h : n<s.length) :
    run x (tap k n) 164=accum s (a && b) (n+1) := by
  have e := site (reached (receipt g l) (n:=n+1) (by rw [size];omega))
  rw [←run_add,accum,held,List.take_append_of_le_length h] at e
  exact e

theorem physical (g : Launch x k (held s) a b) (l : 0<k) (dense : Bool) (t : Nat) :
    report dense x t ↔ ∃n<s.length,run x (tap k n) 164=true ∧ t=slot k n := by
  rw [exactReport g l]
  apply exists_congr
  intro n
  apply and_congr_right
  intro u
  rw [gateBit g l u]

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
