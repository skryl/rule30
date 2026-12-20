import Rule30.GridRevisitClockRailBeatCount
import Rule30.LampStopQuintDigitUp

/-!
On a single row, every further 60 sites of the stationary clock
field lift the pulse delay by 45 ticks. In digit units this raises
the countdown by 15. The phase at the new port is unchanged, and
the independent marker bit is inverted.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

def five (r : Digit.D) (b : Bool) :=
  Digit.quartet r b ++ [⟨10,Digit.gain (Digit.next r),pulse,Digit.lead r (!b)⟩]

theorem coupler : ∀r : Digit.D,∀b : Bool,
    Forward.inspect pulse (Digit.lead r (!b)) (five r b) bits
      (Digit.phase r) pulse (Digit.lead r b)=true ∧
    Forward.gain (five r b)=45 ∧ Forward.length (five r b)=60 := by
  decide +kernel

theorem extend (a : 2≤n) (h : Digit.Ready x n i r b) (u : drop x n=stock) :
    Digit.Ready x (n+60) (i+3) r (!b) ∧ drop x (n+60)=stock := by
  obtain ⟨w,g⟩ := Stage.unpack (u.trans repeats)
  obtain ⟨c,y,e⟩ := coupler r b
  have q := Primed.advance (k:=i) a c h (by rw [e];exact w)
  rw [e,y,show 15*i+Digit.phase r+45=Digit.delay (i+3) r by unfold Digit.delay;omega] at q
  exact ⟨q,g⟩

theorem Live.extend (h : Live x n k) : Live x (n+60) (k+15) := by
  obtain ⟨i,r,b,e,f⟩ := h.digits
  obtain ⟨u,v⟩ := Beat.extend h.pos f h.feed
  exact ⟨by omega,⟨_,_,_,by omega,u⟩,v⟩

theorem Live.seek (h : Live x n k) (m : Nat) : Live x (n+60*m) (k+15*m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact ih.extend

end Rule30.Grid.Revisit.ClockRail.Beat
