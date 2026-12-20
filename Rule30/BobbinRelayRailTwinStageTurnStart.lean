import Rule30.BobbinRelayRailTwinStageTurnRead
import Rule30.BobbinRelayRailTwinStageTurnEnterLow
import Rule30.BobbinRelayRailTwinStageTurnEnterHigh
import Rule30.BobbinRelayRailTwinStageTurnMergeLow
import Rule30.BobbinRelayRailTwinStageTurnMergeHigh

/-!
The rear marker has finished its work. Its count is preserved, and the
common following marker lets either outcome drive the same future records.
The second selector is still distinct through this entire transition.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

def program (k : Nat) (s : Tape) := Stage.load k (Rec.concat enter 1254 s)
def initial (a b : Bool) (k : Nat) (s : Tape) := seed a b (program k s)

theorem move {x : Tape} {n i j : Nat} {a b : Bool} (hn : 2≤n)
    (h : Pair x n (marker a) (rear b) i j) (w : Window x n 1254 enter) :
    Pair x (n+1254) (lead a) endMark (i+57) (j+10) := by
  constructor
  · cases a
    · exact EnterLow.active hn h.forward w
    · exact EnterHigh.active hn h.forward w
  · cases b
    · exact MergeLow.active h.backward w
    · exact MergeHigh.active h.backward w

theorem start (a b : Bool) (k : Nat) (s : Tape) :
    Pair (steps (initial a b k s) 13) (last k 0+1) (lead a) endMark
      (132*k+57) (rate b*k+10) ∧
    drop (steps (initial a b k s) 13) (last k 0+1)=s := by
  obtain ⟨p,t⟩ := Stage.execute a b k (Rec.concat enter 1254 s)
  obtain ⟨w,d⟩ := unpack t
  rw [show last k 0+1=Stage.ray k+1+1254 by unfold last;omega]
  exact ⟨move (by unfold Stage.ray;omega) p w,d⟩

theorem tail (a b : Bool) (k : Nat) (s : Tape) :
    drop (initial a b k s) (last k 0+1)=raw s := by
  obtain ⟨h,d⟩ := start a b k s
  exact suffix h (by omega) d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
