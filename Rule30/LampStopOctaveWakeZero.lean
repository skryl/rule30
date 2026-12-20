import Rule30.LampStopOctaveWakeZeroCheck

/-!
A five-cell continuation consumes the wake and the next delay digit.
The input can have any unbounded quotient. This tests divisibility
by four, so it is a zero test on the low two bits only.
-/
namespace Rule30.LampStop.Octave.WakeZero
open Grid.Revisit.PhaseCounter.Fork.Wake.Half (clock size detail Full time parity)
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
open Half.Band (Idle)

variable {x : Row} {j : Int} {T t k : Nat} {odd d u r : Bool}

theorem prepare (z : Strip x (j-5) 5 (phase ((136-T%136)%136)))
    (h : Idle (fun i => clock ((68-T%68)%68+i)) x j (T+t)) :
    Strip (frame x T) (j-5) 5 24 := by
  let s := (136-T%136)%136
  have step (i : Nat) :
      phase (s+i)<2^5 ∧ HiddenFollow.Phase.eff (phase (s+i))=edge (s+i) ∧
      ∀q : Fin 4,HiddenFollow.Phase.eff q.val=clock ((68-T%68)%68+i) →
      HiddenTile.tick (2^5*q.val+phase (s+i))%2^5=phase (s+(i+1)) := by
    have e := stable (s+i)
    rw [Nat.add_assoc,clock,show (s+i)%68=((68-T%68)%68+i)%68 by unfold s;omega] at e
    exact e
  have g := (Half.Band.idle (c:=fun i => edge (s+i)) (vAt:=fun i => phase (s+i))
    (u:=fun i => clock ((68-T%68)%68+i)) (t:=T) (by decide) step z
    (fun i l => h i (by omega))).1
  have a : phase (s+T)=24 := by
    rw [phase,show (s+T)%136=0 by unfold s;omega]
    rfl
  rw [a] at g
  exact g

theorem atTime (k : Nat) : phase (time k)=inlet (parity (k/2)) := by
  by_cases f : k/2%2=1
  · rw [phase,show time k%136=25 by unfold time;omega,parity,decide_eq_true f]
    decide +kernel
  rw [phase,show time k%136=93 by unfold time;omega,parity,decide_eq_false f]
  decide +kernel

theorem contact (h : Full x j (time k) (parity k) d u)
    (z : Strip x (j-5) 5 24) :
    Strip (frame x (time k)) (j-5) 5 (inlet (parity (k/2))) :=
  by
    have a := (Half.Band.idle (vAt:=phase) (by decide) stable z h.1).1
    rw [atTime] at a
    exact a

theorem active (s : Strip x j (size odd d u) (detail odd d u))
    (z : Strip x (j-5) 5 (inlet r)) :
    Strip (frame x 22) (j-5) 8 (byte odd d u r) ∧
    frame x 22 (j-5)=(u && !odd && !r) := by
  have a := HiddenTile.Pace.join z s (by cases r <;> decide)
  have g : Packet.Has (HiddenTile.Fir.view x (j-5)) 0 (5+size odd d u) (joined odd d u r) := by
    intro i l
    rw [HiddenTile.Fir.view,Int.zero_add]
    exact (a i l).symm
  obtain ⟨b,c⟩ := steps odd d u r
  obtain ⟨e,_⟩ := (TagRelay.Sixteen.Ending.begin g).advance b
  rw [HiddenFollow.Phase.Tap.plane] at e
  have f : Strip (frame x 22) (j-5) 8 (byte odd d u r) := by
    intro i l
    have q := e i l
    rw [Int.zero_add] at q
    exact q.symm
  exact ⟨f,by simpa using (f 0 (by decide)).trans c⟩

theorem out (h : Full x j (time k) (parity k) d u)
    (z : Strip x (j-5) 5 24) :
    frame x (time k+22) (j-5)=(u && decide (k%4=0)) := by
  rw [Ruler.add,(active h.2 (contact h z)).2]
  by_cases f : k%4=0
  · simp [f,parity,show k%2=0 by omega,show k/2%2=0 by omega]
  by_cases p : k%2=1
  · simp [parity,p,f]
  simp [parity,show k/2%2=1 by omega,f]

end Rule30.LampStop.Octave.WakeZero
