import Rule30.CompassGrowthCounterRacePairTagShiftPayloadScale

/-!
Install the input strip far to the east of the ordinary station.
On the dying branch locality protects the station through its
first report. On the continuing branch locality suffices until
the protected period takes over. The new strip is the only
dependence of the row on the message bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
open Column (line)

def message (m : Nat) (v : Stream) (t : Nat) :=
  if t%22=0 then true else if t%22=1 then v (t/22)
  else decide (t%22=2 ∧ t/22=m)

abbrev used (t : Nat) := t%11=0 ∨ t%11=2 ∨ t%22=1

/-- Entries of v beyond the first m+1 are free filler bits.
The sufficient scale works for every choice of them. -/
def strip (m : Nat) (v : Stream) (t : Nat) :=
  if decide (used t) then message m v t else v (m+1+t)

def core (n : Nat) (b : Bool) := if b then extra n n else finite n
def baseRow (n m : Nat) (b : Bool) :=
  run (code.row (core n b)) (92+phaseIn m)

def boardFor (n m : Nat) (b : Bool) (v : Stream) :=
  load (baseRow n m b) (port n m) (strip m v) (span m)

def ready (n m : Nat) (b : Bool) (v : Stream) :=
  room n m ∧ ∀t<span m, used t →
    run (boardFor n m b v) (gap n m+t) (farPort n m)=run (boardFor n m b v) t (port n m)

variable {n m t : Nat} {v : Stream} {b : Bool}

theorem core_field (n : Nat) (b : Bool) :
    code.row (core n b)=field n (if b then some n else none) := by
  cases b
  · exact finite_row _
  exact extra_row (Nat.le_refl n)

theorem in_strip (n m : Nat) (b : Bool) (v : Stream) (q : Int)
    (e : q≤44*↑(block n)+256 ∨ port n m<q) :
    boardFor n m b v q=baseRow n m b q := by
  apply region
  unfold port at *;omega

theorem isolated (a : room n m) (b : Bool) (v : Stream) :
    clear (boardFor n m b v) (port n m) := by
  intro q h
  rw [in_strip _ _ _ _ _ (.inr h),baseRow,core_field]
  apply high_blank
  unfold port block at h
  unfold room block at a
  unfold stopAt Race.head amount phaseIn
  omega

theorem setup (a : sufficient n m) (b : Bool) (v : Stream) : ready n m b v :=
  ⟨a.1,fun _ l _ => arrive (power (isolated a.1 b v) a.2) l⟩

theorem base_line (n m : Nat) (b : Bool) (t : Nat) :
    line (baseRow n m b) t=Column.earlier (core n b) (phaseIn m+t) := by
  rw [line,Column.column,baseRow,←run_add,Nat.add_assoc];rfl

theorem common_row (n m : Nat) (b : Bool) (v : Stream) (t : Nat) (q : Int)
    (l : q+↑t≤44*↑(block n)+256) :
    run (boardFor n m b v) t q=run (baseRow n m b) t q := by
  apply light_cone
  intro j _ u
  exact in_strip _ _ _ _ _ (.inl (by omega))

theorem dry_column (v : Stream) (l : t≤stopTime n m+11) :
    line (boardFor n m false v) t=Column.earlier (finite n) (phaseIn m+t) := by
  rw [←show line (baseRow n m false) t=Column.earlier (finite n) (phaseIn m+t)
      from base_line _ _ _ _]
  exact common_row _ _ _ _ _ _ (by unfold stopTime close at l;omega)

theorem arm_date (a : room n m) :
    92+phaseIn m+(gap n m+7)=change (n+1) := by
  have e := initial a
  unfold change;unfold block at e;omega

theorem high_core (a : room n m) :
    Beacon.Armed (run (baseRow n m true) (gap n m+7)) 0 := by
  rw [baseRow,←run_add,arm_date a,core_field]
  exact armed (by unfold amount;omega : n+1<amount n)

theorem high_board (a : room n m) (v : Stream) :
    Beacon.Armed (run (boardFor n m true v) (gap n m+7)) 0 := by
  have g := high_core a
  have e := initial a
  refine ⟨Stop.Wave.below g.live ?_,?_⟩
  · intro q l
    change q<13 at l
    exact common_row _ _ _ _ _ _ (by omega)
  rw [common_row _ _ _ _ _ _ (by unfold Queue.Flare.terminal Queue.Flare.gate;omega)]
  exact g.held

theorem wet_column (a : room n m) (v : Stream) (t : Nat) :
    line (boardFor n m true v) t=Column.earlier (extra n n) (phaseIn m+t) := by
  rw [←show line (baseRow n m true) t=Column.earlier (extra n n) (phaseIn m+t)
      from base_line _ _ _ _]
  by_cases h : t<gap n m+10
  · have e := initial a
    exact common_row _ _ _ _ _ _ (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show gap n m+7≤t by omega)
  rw [line,line,Column.column,Column.column,run_add,run_add _ (gap n m+7) u,
    Column.final_period (secure (high_board a v)) (by omega),
    Column.final_period (secure (high_core a)) (by omega)]

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
