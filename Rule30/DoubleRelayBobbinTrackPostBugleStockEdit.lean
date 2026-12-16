import Rule30.DoubleRelayBobbinTrackPostBugleStockSwitch

/-! The same 24-sample test works over the whole trajectory
even with a diagnostic single-site edit at an arbitrary gate. -/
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
open Flight (listen)

variable {x : Row} {k m : Nat} {s : List Bool} {a b : Bool}

theorem transfer (x : Row) (t d j : Nat) :
    Triple (edited x (t+d)) (t+j) ↔ Triple (edited (run x t) d) j := by
  simp only [Triple,Nat.add_assoc,column]

theorem altered (g : Launch x k s a b) (l : 0<k) (r : m≤s.length) (dense : Bool) (t : Nat) :
    listen dense (edited x (64360*k+138628*m)) t ↔
      ∃n,n+1<s.length ∧ flip m (n+1) (accum s (a && b) (n+1))=true ∧ t=slot k n := by
  have h := receipt g l
  have u : clocks k s≤100 := (Selvedge.padding _).1
  constructor
  · rintro ⟨d,e,f,q⟩
    have z : 64360*k<t+138146 := by
      apply Nat.lt_of_not_ge
      intro w
      rw [Bugle.far x (by omega)] at d
      rw [Bugle.far x (by omega)] at e
      rw [Bugle.far x (by omega)] at f
      exact guard g w ⟨d,e,f⟩
    rw [show t+191329=64360*k+(t+191329-64360*k) by omega,portion,switched h u r] at q
    obtain ⟨n,p,w,e⟩ := q
    cases n with
    | zero => omega
    | succ n => exact ⟨n,p,w,by unfold slot;omega⟩
  rintro ⟨n,p,q,rfl⟩
  have a : Triple (edited x (64360*k+138628*m)) (slot k n) := by
    rw [slot,Nat.add_assoc,transfer]
    exact stamped h r (by omega)
  refine ⟨a.1,a.2.1,a.2.2,?_⟩
  rw [show slot k n+191329=64360*k+(138628*(n+1)+53183) by unfold slot;omega,portion,
    switched h u r]
  exact ⟨n+1,p,q,rfl⟩

theorem intervention (k : Nat) (s : List Bool) (a b dense : Bool) (r : m≤s.length)
    (t : Nat) :
    let x := encoding.row (pack k s a b)
    listen dense (edited x (64360*(k+1)+138628*m)) t ↔
      ∃n<s.length,flip m (n+1) (run x (tap (k+1) n) 164)=true ∧ t=slot (k+1) n := by
  intro x
  have g : Launch x (k+1) (held s) a b := by
    rw [show x=encoding.row (pack k s a b) from rfl,realize,decoded]
    exact ready _ _ _ _
  have h := Nat.zero_lt_succ k
  rw [altered g h (m:=m) (by rw [size];omega)]
  apply exists_congr
  intro n
  rw [size,Nat.add_lt_add_iff_right]
  apply and_congr_right
  intro u
  rw [gateBit g h u,accum,held,List.take_append_of_le_length u,accum]

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
