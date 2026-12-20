import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoCause

/-!
Two causal tests at different ages of the same decision.
Changing only the low input at a hold changes its direction
write. Changing only that generated direction on an odd hold
changes the subsequent signed write with unchanged operands.
Such an odd hold occurs in every four consecutive polls.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Packet (Has)
set_option maxHeartbeats 1750000
set_option maxRecDepth 6000

def invertLow (u : Pulse.State) : Pulse.State := {u with lo:=!u.lo}
def alternative (s : Pulse.State) (k : Nat) := edit s k (invertLow (exec s k))
def changedDir (s : Pulse.State) (k : Nat) := Rule30.run (alternative s k) 1 (site k+2)

variable {s : Pulse.State} {k : Nat}

def delay (a : Pulse.State) :=
  if a.en then (if a.lo then 3 else 1) else (if a.lo then 0 else 2)

theorem nextOdd (s : Pulse.State) (k : Nat) :
    ∃m,k≤m ∧ m<k+4 ∧ (exec s m).en=false ∧ (exec s m).lo=true := by
  have w : ∀p u d b : Bool,let a : Pulse.State := ⟨p,u,d,b⟩
      delay a<4 ∧ (exec a (delay a)).en=false ∧ (exec a (delay a)).lo=true := by decide +kernel
  obtain ⟨r,h⟩ := w (exec s k).en (exec s k).lo (exec s k).dir (exec s k).hi
  change delay (exec s k)<4 at r
  exact ⟨k+delay (exec s k),by omega,by omega,by rw [execAdd]; exact h⟩

theorem lowOnly (s : Pulse.State) (k : Nat) (i : Int) :
    alternative s k i≠poll (endless s) k i ↔ i=site k+2 := by
  have u : Has (alternative s k) (site k) 5 (invertLow (exec s k)).bits :=
    reload (s:=s) (k:=k) (u:=invertLow (exec s k)) rfl 0
  obtain ⟨a,b,c,_⟩ := Pulse.sites u
  obtain ⟨d,e,f,_⟩ := Pulse.sites (infinite s k)
  by_cases p : i=site k
  · subst i;rw [a,d];simp [invertLow];omega
  by_cases q : i=site k+1
  · subst i;rw [b,e];simp [invertLow]
  by_cases l : i=site k+2
  · subst i;rw [c,f];simp [invertLow]
  rw [alternative,edit,place,if_neg (by omega)]
  simp [l]

theorem decision (a : (exec s k).en=false) :
    changedDir s k=(!direction (endless s) k) ∧
    Rule30.run (alternative s k) 12288 (site (k+1)+1)=changedDir s k := by
  have h := infinite s k
  have u : Has (alternative s k) (site k) 5 (invertLow (exec s k)).bits :=
    reload (s:=s) (k:=k) (u:=invertLow (exec s k)) rfl 0
  have v : Has (Rule30.run (alternative s k) 12288) (site (k+1)) 5
      (op (invertLow (exec s k))).bits :=
    reload (s:=s) (k:=k) (u:=invertLow (exec s k)) rfl 1
  have g : changedDir s k=(op (invertLow (exec s k))).dir := by
    change localRule (alternative s k (site k+2-1))
      (alternative s k (site k+2)) (alternative s k (site k+2+1))=_
    obtain ⟨_,b,c,d,_⟩ := Pulse.sites u
    rw [show site k+2-1=site k+1 by omega,show site k+2+1=site k+3 by omega,b,c,d]
    simp [op,Pulse.State.write,invertLow,a,localRule]
  rw [g,h.hold a]
  exact ⟨by simp [op,Pulse.State.write,invertLow,a],(Pulse.sites v).2.1⟩

theorem route (s : Pulse.State) (k : Nat) :
    let z := endless s
    ∃m,k≤m ∧ m<k+4 ∧ enabled z m=false ∧ enabled z (m+1)=true ∧
      changedDir s m=(!direction z m) ∧ trial s m (site (m+1)+1)=(!dir z (m+1)) ∧
      Pulse.read (trial s m) (site (m+1))=value z (m+1) ∧
      Pulse.written (trial s m) (site (m+1))=(out z (m+1)+2)%4 := by
  obtain ⟨m,l,u,a,b⟩ := nextOdd s k
  have h := infinite s
  have w := (h m).state.1.trans a
  exact ⟨m,l,u,w,by rw [(h.step m).1,w];rfl,(decision a).1,(cause a b).2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
