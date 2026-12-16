import Rule30.CompassQueueFlareReelLatchSignal

/-! Both clears act on the literal head at the same site. The next low contact is always 22 ticks later and advances under the ordinary cyclic tag transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}

/-- Every low contact has the same 22-tick spacing. The high strobe is selected
from the current low row alone, two ticks later on the one-pair branch. -/
def highAt (f : Nat → Row) (s : Nat) := s + if f s 7 then 3 else 1
def inspect (f : Nat → Row) (s j : Nat) :=
  let u := s+22*(j/2)
  decode (f (if j%2=0 then u else highAt f u))

def Round (f : Nat → Row) (s n : Nat) (b : Bool) :=
  decode (f s)=low (live (n+1)) ∧ f s 8=false ∧
  decode (f (highAt f s))=high (b::live n) ∧ f (highAt f s) 9=b ∧
  decode (f (s+22))=low (if b then live (n+1) else live n)

variable {n : Nat} {b : Bool} {g : Nat → Row}

theorem Round.copy (h : Round f s n b) (l : ∀i,i≤s+22 → g i=f i) : Round g s n b := by
  have e : highAt g s=highAt f s := by rw [highAt,l _ (by omega)];rfl
  rw [Round,e,l _ (by omega),l _ (by unfold highAt;split <;> omega),l _ (by omega)]
  exact h

theorem Round.steps (h : Round f s n b) :
    Spool.Next (decode (f s)) (high (true::live n)) ∧
    Spool.Next (decode (f (highAt f s))) (decode (f (s+22))) := by
  rw [h.1,h.2.2.1,h.2.2.2.2]
  refine ⟨first_zero _,?_⟩
  cases b
  · exact second_zero _
  rw [if_pos rfl,←end_pair]
  exact second_step _

theorem Round.nonempty (h : Round f s n b) :
    ¬CTS.halted (decode (f s)) ∧ ¬CTS.halted (decode (f (highAt f s))) :=
  ⟨h.steps.1.1,h.steps.2.1⟩

theorem Pool.double_strobe (h : Pool f) (d : Nat) : highAt f (start d)=early d := by
  rw [highAt,h _ _ (by decide),same (j:=38+7+39*6) (by unfold start;omega)]
  rfl

theorem Pool.single_strobe (h : Pool f) (d k : Nat) :
    highAt (once f d) (lowAt d k)=late d k := by
  have u : once f d (lowAt d k) 7=true :=
    (word_bit _ 6 (show 1<6 by decide)).symm.trans (by rw [(h.left d k).low];rfl)
  rw [highAt,u,if_pos rfl]
  rfl

theorem Pool.two (h : Pool f) (d : Nat) : Round f (start d) 1 true := by
  rw [Round,h.double_strobe,show start d+22=start (d+2) by unfold start;omega]
  exact ⟨(h.low d).1,(h.low d).2,(h.high d).1,(h.high d).2.1,(h.low _).1⟩

theorem Pool.first_clear (h : Pool f) (d : Nat) : Round (once f d) (start d) 1 false := by
  have e : once f d (start d)=f (start d) := before _ (by unfold early;omega)
  have u : highAt (once f d) (start d)=early d := by
    rw [highAt,e,←highAt,h.double_strobe]
  rw [Round,u,e,show start d+22=lowAt d 0 by unfold lowAt;omega]
  exact ⟨(h.low d).1,(h.low d).2,(h.high d).2.2.1,(h.high d).2.2.2,(h.one_low d 0).1⟩

theorem Pool.one (h : Pool f) (d k : Nat) : Round (once f d) (lowAt d k) 0 true := by
  rw [Round,h.single_strobe,show lowAt d k+22=lowAt d (k+1) by unfold lowAt;omega]
  exact ⟨(h.one_low d k).1,(h.one_low d k).2,(h.one_high d k).1,
    (h.one_high d k).2.1,(h.one_low d (k+1)).1⟩

theorem Pool.second_clear (h : Pool f) (d k : Nat) : Round (twice f d k) (lowAt d k) 0 false := by
  have e : twice f d k (lowAt d k)=once f d (lowAt d k) := before _ (by unfold late;omega)
  have u : highAt (twice f d k) (lowAt d k)=late d k := by
    rw [highAt,e,←highAt,h.single_strobe]
  rw [Round,u,e,show lowAt d k+22=lowAt d (k+1) by unfold lowAt;omega]
  exact ⟨(h.one_low d k).1,(h.one_low d k).2,(h.one_high d k).2.2.1,
    (h.one_high d k).2.2.2,h.empty d k⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch
