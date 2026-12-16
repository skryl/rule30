import Rule30.HiddenTileHollyApexQuintCode
import Rule30.TagRelayApexBeaconLongRun

/-! The 13 arriving phases physically merge into four countdowns
and one cycling case. One immutable command then drives every visit. -/
namespace Rule30.TagRelay.Apex.Bank.Quint
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.TagRelay.Sixteen.Switch
  (Program slot cost eval on_slot ticks distance eval_append ticks_append distance_append)
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000

def adapter : Program :=
  slot true 3 0 ++ slot true 5 0 ++ slot true 12 0 ++ slot true 4 10 ++
  slot true 9 10 ++ slot true 11 10 ++ slot true 13 10 ++ slot true 15 10 ++
  slot true 2 12 ++ slot true 7 3 ++ slot true 8 4

def initial (v : Five) : Nibble :=
  [5,4,0,4,0,4,0,1,4,4,0,4,4,0,0,0,4,4,4,6,4,4,0,0,4,6,4,0,6,0,0,4][v.val]!

theorem translate (v : Five) : Lift.arrive (eval adapter (arrive v))=initial v := by
  simp only [adapter,eval_append,on_slot]
  decide +revert +kernel

theorem length : ticks adapter=69619 ∧ Rule30.TagRelay.Sixteen.Switch.distance adapter=29040 := by
  simp only [adapter,ticks_append,distance_append,(cost true _ _).1,(cost true _ _).2]
  decide +kernel

def cycleCmd := slot true (Cross.arrive 0) (Cross.arrive 5) ++ slot true 0 0 ++ [.spin 35]
def period := 86027
def program : Stream.Program := fun _ => Bridge.command cycleCmd
def date (k : Nat) := 56+42*k
def state (v : Five) := Stream.state program (initial v)
def rank (i : Nibble) : Nat := [1,6,8,12,12,0,5,11,12,12,9,10,2,7,4,3][i.val]!

theorem geometry : Bridge.date cycleCmd=period ∧ Bridge.gap cycleCmd=6889 := by
  simp only [Bridge.date,Bridge.gap,cycleCmd,ticks_append,distance_append,
    (cost true _ _).1,(cost true _ _).2]
  exact ⟨rfl,rfl⟩

theorem fits (k : Nat) : Beacon.Long.Fits 56 (program k) := by
  intro x y i g
  change Ready x (Bridge.drive cycleCmd y) i at g
  change Beacon.Long.Frame 56 x (Bridge.date cycleCmd) i
  rw [Bridge.drive,Cross.issue,geometry.2] at g
  rw [geometry.1]
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

theorem clock (k : Nat) : Stream.clock program k=period*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Stream.clock,ih,Nat.mul_succ]
    exact congrArg _ geometry.1

theorem next (i : Nibble) : rank (Bridge.station cycleCmd i)=
    if rank i=12 then 12 else rank i-1 := by
  simp only [Bridge.station,cycleCmd,eval_append,on_slot]
  decide +revert +kernel

theorem countdown (v : Five) (k : Nat) : rank (state v k)=
    if rank (initial v)=12 then 12 else rank (initial v)-k := by
  induction k with
  | zero => simp [state,Stream.state];split <;> omega
  | succ k ih =>
    change rank (Bridge.station cycleCmd (state v k))=_
    rw [next,ih]
    have h := (by decide +kernel : ∀i : Nibble,rank i≤12) (initial v)
    split <;> split <;> omega

theorem gate (v : Five) : (stop v=0 ∧ rank (initial v)=12) ∨
    (stop v≠0 ∧ rank (initial v)≠12 ∧ stop v≤date (rank (initial v)) ∧
      (rank (initial v)=0 ∨ date (rank (initial v)-1)<stop v)) := by
  decide +revert +kernel

theorem flag (v : Five) (k : Nat) : state v k=5 ↔ atPop v (date k)=[] := by
  rw [←(by decide +kernel : ∀i : Nibble,rank i=0 ↔ i=5),countdown,times]
  have h := gate v
  unfold date at *
  split <;> omega

end Rule30.TagRelay.Apex.Bank.Quint
