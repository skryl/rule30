import Rule30.LampStopOctaveHalfGateCheck
import Rule30.HiddenTileRelayPulse

/-!
A physical operation on a generated remainder and the next digit of
the quotient. Five new cells provide a clock with a 136-tick period.
The choice of one initial selector cell complements the second input.
The same four rays supply a sum, complemented carry and two other bits.
The outgoing first-break time carries the remaining unbounded delay.
-/
namespace Rule30.LampStop.Octave.Half.Gate
open HiddenFollow.Phase (eff)
open HiddenFollow.Phase.Tap (plane)
open HiddenTile (Strip tick)
open HiddenTile.Relay (put)
open HiddenTile.Fir (view)
open Packet (Has)
open Ruler (frame)

def second (k : Nat) := parity (k/2)
def arm (m : Bool) (k : Nat) := active m (second k)
def endTime (m : Bool) (k : Nat) := time k+age (arm m k) (parity k)
def ground (j : Int) (m : Bool) (y : Row) : Row := fun i =>
  if i<j-5 then y i else (seed m).testBit (i-(j-5)).toNat

def Cells (z : Row) (j : Int) (a d : Bool) :=
  z j=(!(a && d)) ∧ z (j+1)=(d || !a) ∧ z (j+2)=a ∧ z (j+3)=(a ^^ d)

variable {x y : Row} {j : Int} {t k : Nat} {m q a d : Bool}

theorem steady (m : Bool) (i : Nat) :
    layer m i<2^5 ∧ eff (layer m i)=edge m i ∧
    ∀r : Fin 4,eff r.val=clock i →
      tick (2^5*r.val+layer m i)%2^5=layer m (i+1) := by
  have z := checked m ⟨i%136,by omega⟩
  dsimp only [layer,clock,edge] at z ⊢
  rw [Nat.mod_mod,show i%136%68=i%68 by omega,
    show (i%136+1)%136=(i+1)%136 by omega] at z
  exact z

theorem stage (k : Nat) : time k=136*(k/4)+136+residue (second k) := by
  unfold time residue second parity
  by_cases h : k/2%2=1
  · rw [decide_eq_true h,Bool.toNat_true];omega
  rw [decide_eq_false h,Bool.toNat_false];omega

theorem course (h : Front x j (time k) d) (w : Strip x (j-5) 5 (seed m)) :
    Strip (frame x (time k)) (j-5) 5 (inlet (arm m k)) ∧
    Band.Idle (edge m) x (j-5) (time k) := by
  obtain ⟨v,z⟩ := Band.idle (by decide) (steady m) w h.1
  have e : layer m (time k)=layer m (residue (second k)) := by
    unfold layer
    rw [show time k%136=residue (second k)%136 by rw [stage];omega]
  rw [e,wake] at v
  exact ⟨v,z⟩

theorem joint (w : Strip x (j-5) 5 (inlet a)) (v : Strip x j 14 (code d)) :
    Strip x (j-5) 19 (joined a d) :=
  HiddenTile.Pace.join w v (by cases a <;> decide)

theorem outputBits (w : Strip x j 19 (joined (active m q) d)) :
    Cells (frame x 10) j (active m q) d := by
  have f : Has (view x j) 0 19 (joined (active m q) d) := by
    intro i l
    rw [view,Int.zero_add]
    exact (w i l).symm
  obtain ⟨g,_⟩ := (TagRelay.Sixteen.Ending.begin f).advance (arithmetic m q d)
  rw [plane] at g
  have f0 := g 0 (by decide)
  have f1 := g 1 (by decide)
  have f2 := g 2 (by decide)
  have f3 := g 3 (by decide)
  simp only [view,Int.zero_add,Int.natCast_zero,Int.add_zero,Int.natCast_one] at f0 f1 f2 f3
  cases m <;> cases q <;> cases d <;> exact ⟨f0.symm,f1.symm,f2.symm,f3.symm⟩

theorem onward (w : Band.Idle (edge m) x j (time k))
    (f : Strip (frame x (time k)) j 19 (joined (arm m k) d)) :
    Band.Flight (edge m) x j (time k+age (arm m k) d) 6 (output (arm m k) d) := by
  apply Band.flight w f (first m (second k) d).1
  intro i
  rw [edge,edge,show (residue (second k)+i)%136=(time k+i)%136 by rw [stage];omega]

theorem crossed (h : Front x j (time k) d) (w : Strip x (j-5) 5 (seed m)) :
    Band.Flight (edge m) x (j-5) (time k+age (arm m k) d) 6 (output (arm m k) d) ∧
    Cells (frame x (time k+10)) (j-5) (arm m k) d := by
  obtain ⟨a,b⟩ := course h w
  have s := joint a h.2
  exact ⟨onward b s,by rw [Ruler.add];exact outputBits s⟩

theorem firstBreak (h : Front x j (time k) d) (w : Strip x (j-5) 5 (seed m)) :
    ¬Band.Pair (edge m) (frame x (time k+age (arm m k) d)) (j-5) (time k+age (arm m k) d) := by
  have z := (crossed h w).1.2
  intro b
  obtain ⟨q,u,f⟩ := b.small
  have g : eff q.val=eff (output (arm m k) d) := by
    have p : q.val%4=output (arm m k) d%4 := by
      change q.val%2^2=output (arm m k) d%2^2
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases l : i<2
      · rw [←u _ l,←z _ (by omega)]
      simp [l]
    rw [eff,eff,p,show q.val%2=output (arm m k) d%2 by omega]
  rw [g,edge,show (time k+age (arm m k) d)%136=(residue (second k)+age (arm m k) d)%136 by
    rw [stage];omega] at f
  exact (first m (second k) d).2 f

theorem table (h : Front x j (time k) (parity k)) (w : Strip x (j-5) 5 (seed true)) :
    Cells (frame x (time k+10)) (j-5) (second k) (parity k) := by
  have z := (crossed h w).2
  rwa [show arm true k=second k by unfold arm active;cases second k <;> decide] at z

end Rule30.LampStop.Octave.Half.Gate
