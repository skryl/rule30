import Rule30.CompassQueueHalfGap

/-!
On Queue use a free running three-phase strobe. At the fourth and
then every seventh new record, light the bit if its phase immediately
follows that of the preceding record. Nothing else about the gap is
used. The three sensing heads have the same controller as on Ring.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half
namespace Depth
open Echo (Trace rows)
open CTS (Program)
open Ring.Peak (gap)

def light (t u : Nat) := decide ((t+1)%3=u%3)

def probe (L : Trace) (k t : Nat) (z : Spot) :=
  ∃ v, links (link L) k t v ∧ link L v z.time ∧ z.lit=light v z.time

def device (L : Trace) : Device where
  start := probe L 3 0
  step a := probe L 6 a.time

def spot (s i : Nat) : Spot :=
  ⟨date s (7*i+4),light (date s (7*i+3)) (date s (7*i+4))⟩

theorem localProbe {L : Trace} {s : Nat} (h : Stream (link L) s) (k i : Nat) (z : Spot) :
    probe L k (date s i) z ↔ z=⟨date s (i+k+1),light (date s (i+k)) (date s (i+k+1))⟩ := by
  cases z with
  | mk t b =>
    simp only [probe,h.take,h _,exists_eq_left,Spot.mk.injEq]
    exact ⟨by rintro ⟨rfl,g⟩;exact ⟨rfl,g⟩,by rintro ⟨rfl,g⟩;exact ⟨rfl,g⟩⟩

private theorem residue (i r : Nat) : (2^(12*i+r):Nat)%3=2^r%3 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,show 12*i+12+r=12*i+r+12 by omega,Nat.pow_add,show 2^12=4096 by decide]
    omega

theorem reading (n i : Nat) (a : i≤n) : (spot (base n) i).lit=true ↔ i<n := by
  simp only [spot,light,decide_eq_true_eq]
  rw [show 7*i+4=7*i+3+1 by omega,nextDate _ (7*i+3),elapsed,joinClock,suffix n i a,fourth]
  split
  · have e : (2^(12*i+3):Nat)%3=2 := residue i 3
    omega
  have e : (2^(12*i+6):Nat)%3=1 := residue i 6
  omega

def line (p : Program) (n : Nat) :
    Line (device (rows (data p).length ((code p).row (tape n)))) n where
  pos := spot (base n)
  origin z := by
    have h := localProbe (installed p (tape n)) 3 0 z
    rw [opening] at h
    exact h
  light := reading n
  hop i _ z := by
    have h := localProbe (installed p (tape n)) 6 (7*i+4) z
    rw [show 7*i+4+6=7*(i+1)+3 by omega] at h
    exact h
  later i _ := later _ (by omega)

/-- Independent of the board contents. Its strobe interval is fixed
by the header length. The meaning of the signal refers to the single
four-rule target throughout. -/
theorem anyBoard (p : Program) (n : Nat) :
    report (device (rows (data p).length ((code p).row (tape n)))) ↔
      Halts CTS.next target.marked (CTS.initial program (tape n)) := by
  rw [source]
  exact (line p n).correct

theorem correct (n : Nat) :
    report (device (rows (data program).length ((code program).row (tape n)))) ↔
      Halts CTS.next target.marked (CTS.initial program (tape n)) :=
  anyBoard program n

end Depth
end Rule30.Rotor.Front.Pair.Compass.Queue.Half
