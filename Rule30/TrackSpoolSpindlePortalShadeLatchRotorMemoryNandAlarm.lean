import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNandFlow
import Rule30.GridRevisitClockRailEightCounter

/-!
Close the same finite script with the eight-sample stationary
receiver. The closing location and time depend on command sizes
alone. All-time equivalence concerns this finite script only.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 26000000

namespace Shade.Latch.Rotor.Memory.Nand
open Grid.Revisit

namespace Count.Flow.Alarm

def threshold (v : List Choice) := 33*buffer v+44
def anchor (v : List Choice) := wall v+203*threshold v+7847-time v
def finish (v : List Choice) := time v+510*threshold v+17588
def base (v : List Choice) (a : Bool) : Row :=
  fun j => RingScan.row (tape v a) (j-↑(anchor v))
def board (v : List Choice) (a : Bool) := ClockRail.Cap.close (base v a) 11 (finish v)

theorem west (v : List Choice) (a : Bool) :
    HiddenTile.Restart.Past (board v a) (-927-4*↑(finish v)) :=
  ClockRail.Cap.past 11 (finish v) (base v a)

theorem east (v : List Choice) (a : Bool) (j : Int) (l : ↑(anchor v)<j) :
    board v a j=false := by
  rw [board,ClockRail.Cap.close,if_neg (by omega),base,RingScan.row,if_pos (by omega)]

theorem layout (v : List Choice) :
    ClockRail.Cap.Layout (anchor v) (wall v) (time v) 11 (finish v)
      (threshold v+36) (threshold v) := by
  have d : time v≤120*buffer v := by unfold buffer;omega
  have l := Flow.phase v
  unfold anchor finish threshold
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem shifted (v : List Choice) (a : Bool) (r : Nat) :
    drop (ClockRail.snapshot (base v a) (anchor v+r)) r=tape v a := by
  funext j
  rw [drop,ClockRail.snapshot,base,
    show (↑(anchor v+r:Nat)-↑(r+j:Nat)-↑(anchor v):Int)= -↑j by omega,Cadence.tape]

theorem launches (v : List Choice) (a : Bool) (r : Nat) :
    ClockRail.Post (steps (ClockRail.snapshot (base v a) (anchor v+r)) (time v))
      (r+ray v) 0 (result v a) := by
  let x := ClockRail.snapshot (base v a) (anchor v+r)
  have d : drop x (r+2+1)=code v (Renew.adapter .keep Race.tail) := by
    rw [show r+2+1=r+3 by rfl,Rec.split,show drop x r=tape v a from shifted ..]
    exact Rec.tail ..
  have b : x (r+2)=a := congrFun (show drop x r=tape v a from shifted ..) 2
  have h := sends v (by omega) d
  rw [b,show r+2+width v+20=r+ray v by unfold ray;omega] at h
  exact h

theorem delivers (v : List Choice) (a : Bool) :
    ClockRail.Cap.Line (base v a) (anchor v) (wall v) (time v) 11
      (Race.gain false (result v a)*buffer v) (result v a) := by
  have d (r : Nat) :
      drop (ClockRail.snapshot (base v a) (anchor v+r)) (r+wall v)=ClockRail.idle 11 := by
    rw [Rec.split,shifted,exterior]
    rfl
  refine ⟨⟨?_,11,d⟩,d⟩
  intro r
  have h := ClockRail.Post.later (launches v a r) (buffer v)
  rw [ClockRail.pulseAt,Nat.zero_add] at h
  rw [wall,←Nat.add_assoc]
  exact h

theorem hit {v : List Choice} {a : Bool} (h : result v a=false) :
    ClockRail.Eight.hit (board v a) (-6) (finish v-1913) := by
  have d := delivers v a
  rw [h] at d
  simpa only [Nat.mul_zero,Nat.sub_zero] using
    ClockRail.Eight.pass (j:=0) (layout v) d (by rfl)

theorem alarm (v : List Choice) (a : Bool) :
    ClockRail.Eight.rings (board v a) (-6) ↔ result v a=false := by
  constructor
  · intro y
    by_cases h : result v a=false
    · exact h
    exact False.elim (ClockRail.Eight.inhibited (layout v) (delivers v a)
      (Or.inr (by simp [h])) y)
  exact fun h=>⟨_,hit h⟩

end Count.Flow.Alarm

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
