import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarry

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An observer at a fixed physical site sees the next plate after 240 ticks.
Each plate debits six pulses while toggling the stored bit. When i=6q+h
pulses arrive, the first plate after q laps therefore holds h pulses and
parity q. No intervening operation edits the orbit.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

def bits := 0xf8bc62ea3e2ea3e2f18ba8f8a3e2f18ba8f8a3e28f8bc62ea3e28f8a3e28
def stock := Stage.periodic 240 bits.testBit

theorem period (j : Nat) : stock (240+j)=stock j := by
  unfold stock Stage.periodic
  rw [show (240+j)%240=j%240 by omega]

theorem reload : stock=block stock := by
  have h : ∀i : Fin 240, bits.testBit i.val=block (fun _ => false) i.val := by
    decide +kernel
  funext j
  by_cases l : j<240
  · rw [stock,Stage.periodic,Nat.mod_eq_of_lt l]
    exact (h ⟨j,l⟩).trans (Prime.early _ _ _ _ l)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 240≤j by omega)
  rw [period]
  exact (congrFun (Prime.tail word stock) r).symm

theorem steady : Stable stock := by
  unfold Stable
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have g := (full false).shift (Repeat.unscan history stock) 1
    rw [show stack 1=history by rfl,Repeat.packed] at g
    have e := Repeat.unpacked history (block (Repeat.unscan history stock))
    rw [g] at e
    rw [reload,e]
    by_cases l : j<240
    · exact Prime.early _ _ _ _ l
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 240≤j by omega)
    change drop (tape word _) (span word) r=drop (tape word _) (span word) r
    rw [Prime.tail,Prime.tail]
    exact ih _ (by omega)

structure AtPlate (x : Tape) (n i : Nat) (b : Bool) : Prop where
  live : Weight.State x n i (label b)
  field : drop x n=stock

theorem pass (hn : 2≤n) (h : AtPlate x n i b) :
    AtPlate x (n+240) (i+14) (!b) := by
  obtain ⟨g,d⟩ := raw hn h.live (h.field.trans reload)
  exact ⟨g,d⟩

theorem spin (hn : 2≤n) (h : AtPlate x n i b) :
    AtPlate (steps x 168) (n+240) i (!b) := by
  have g := pass hn h
  rw [Nat.add_comm i 14] at g
  exact ⟨g.live.delay,g.live.pulses.split.1.stock g.field steady⟩

theorem step (hn : 2≤n) (h : AtPlate x n (6+i) b) :
    AtPlate (steps x 240) (n+240) i (!b) := by
  have g := pass hn h
  rw [show 6+i+14=20+i by omega] at g
  exact ⟨g.live.delay,g.live.pulses.split.1.stock g.field steady⟩

def parity (j : Nat) := decide (j%2=1)

theorem arrival (hn : 2≤n) (h : AtPlate x n i false) (l : 6*j≤i) :
    AtPlate (steps x (240*j)) (n+240*j) (i-6*j) (parity j) := by
  induction j with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using h
  | succ j ih =>
    rw [Nat.mul_succ] at l
    have g := ih (by omega)
    rw [show i-6*j=6+(i-6*(j+1)) by omega] at g
    have v : parity (j+1)=(!parity j) := by
      unfold parity
      by_cases e : j%2=1
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    rw [Nat.mul_succ 240,steps_add,←Nat.add_assoc,v]
    exact step (by omega) g

theorem divide (hn : 2≤n) (h : AtPlate x n i false) :
    let q := i/6
    AtPlate (steps x (240*q)) (n+240*q) (i%6) (parity q) := by
  rw [show i%6=i-6*(i/6) by omega]
  exact arrival hn h (by omega)

theorem carry (hn : 2≤n) (h : AtPlate x n i false) :
    let q := i/6
    let amount := i%6+(parity q).toNat
    let y := steps x (240*q)
    Distance y (n+240*q+14) amount ∧
      Mark (steps y (12*amount)) (n+240*q+14) (mid (parity q)) ∧
      drop y (n+240*q+14)=tape body stock := by
  have g := divide hn h
  exact write (by omega) g.live (g.field.trans reload)

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
