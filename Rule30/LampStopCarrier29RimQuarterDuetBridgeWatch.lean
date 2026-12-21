import Rule30.LampStopCarrier29RimQuarterDuetBridgeSentry
import Rule30.LampStopCarrier29RimQuarterDuetBridgeSeat

/-! The local word fires on the computed expiry, with the same bank
already in operation. Seven ticks later this same register selects a new
arithmetic command. The detector moves on a fixed ray. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Sentry
open Rearm (Machine)

def date (r : Nat) := 6929+464*r

variable {x : Row} {n r i : Nat} {a : Bank} {s : RingScan.Tape}

theorem watched (u : Report (frame x 6) (n+9717) true (code true r))
    (g : Tap.Working (frame (frame x 6) (base true)) (n+9717) r false)
    (l : r%2=0) : First x (n+9717) (date r) := by
  let t := base true+464*r
  have z := Cue.wait g (Nat.le_refl r)
  rw [rounds,if_pos l,←Ruler.add] at z
  have f := z.data
  change Data (frame (frame x 6) t) (n+9717) seed at f
  have e : departure true (code true r)=t := by
    rw [departure,(coding _ _).1]
    dsimp [t]
    omega
  have q := u.fresh
  rw [e,(coding _ _).2.1] at q
  have j := q 0 (by cases odd (code true r) <;> decide)
  have p : trit (frame (frame x 6) t) (n+9717) 0=warm := by
    rw [j]
    cases odd (code true r) <;> rfl
  change First x (n+9717) (6929+464*r)
  rw [show 6929+464*r=6+t+1 by unfold t;rw [base];simp;omega]
  apply first
  · intro u' h'
    exact (u.silent _ (by omega)).trans (beat_congr (by unfold shift;simp;omega))
  · have b : (502+t)%928=0 := by unfold t;rw [base];simp;omega
    rw [phase,b]
    exact f
  have w := f.next p
  rw [verify.2.2.2,←Ruler.add,←Ruler.add,←Nat.add_assoc] at w
  exact w

theorem contact (h : Machine (frame x 6) n (code true r) (place true a s))
    (l : r%2=0) : First x (n+9717) (date r) := by
  obtain ⟨_,u,_⟩ := attached
    (s:=Sensor.install false true 0 (receiver (Return.body (expand a) s))) h
  exact watched u (mounted h).working l

theorem consumed (h : Machine (frame x 6) n (code true (Tap.trial i)) (place true a s)) :
    let t := date (Tap.trial i)
    let m := n+9717
    First x m t ∧
    frame x (t+7) (-↑(m+10:Nat))=false ∧
    Tap.rest (frame x (t+8)) m=1 ∧
    Tap.rest (frame x (t+8)) (m+2)=Tap.input i ∧
    Tap.rest (frame x (t+9)) (m+2)=(Tap.input i+1)%4 := by
  have f := (mounted h).valid i (Nat.le_refl _)
  dsimp only at f
  rw [decide_eq_false (by omega : ¬Tap.trial i<Tap.trial i),←Ruler.add,
    ←Ruler.add,←Ruler.add,←Ruler.add,←Ruler.add,←Ruler.add] at f
  dsimp only
  have b : base true=6922 := rfl
  rw [show date (Tap.trial i)+7=6+(base true+Tap.dateAt i) by unfold date Tap.dateAt;omega,
    show date (Tap.trial i)+8=6+(base true+(Tap.dateAt i+1)) by unfold date Tap.dateAt;omega,
    show date (Tap.trial i)+9=6+(base true+(Tap.dateAt i+2)) by unfold date Tap.dateAt;omega]
  exact ⟨contact h (by unfold Tap.trial;omega),f⟩

end Sentry
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
