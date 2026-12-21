import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybridStream

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One time-zero installation for indefinitely many instructions. The raw
zero strobe is sampled at a fixed date per instruction whenever the
signed balance is nonnegative. Negative balances have an earlier
first-arrival measurement.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

def boot (a : Script) (p : Bits) := seed p (feed a 0)
def board (a : Script) (p : Bits) := RingScan.row (boot a p)

def control (a : Script) (p : Bits) : Nat → Bits
  | 0 => p
  | j+1 => (a j).change (control a p j)

def pulses (a : Script) (p : Bits) : Nat → Nat
  | 0 => 0
  | j+1 => pulses a p j+(5108+((a j).delta (control a p j)).val)

def balance (a : Script) (p : Bits) (j : Nat) : Int := pulses a p j-5109*(j:Int)
def ray (j : Nat) := 108+87726*j
def read (a : Script) (p : Bits) (j k : Nat) :=
  Rule30.run (board a p) (77+12*k) (-41+12*(k:Int)-87726*(j:Int))

theorem change (a : Script) (p : Bits) (j : Nat) :
    balance a p (j+1)=balance a p j+((a j).delta (control a p j)).val-1 := by
  unfold balance
  rw [pulses]
  omega

theorem before (a : Script) (p : Bits) (j : Nat) :
    let y := steps (boot a p) 62
    Meter.State y (ray j) (pulses a p j) (control a p j) ∧ drop y (ray j)=feed a j := by
  induction j with
  | zero =>
    obtain ⟨h,d⟩ := start p (feed a 0)
    exact ⟨⟨rfl,h⟩,d⟩
  | succ j ih =>
    obtain ⟨h,d⟩ := ih
    rw [packed a j] at d
    rw [show ray (j+1)=ray j+87726 by unfold ray;omega]
    exact (a j).raw (by unfold ray;omega) h d

theorem arrival (a : Script) (p : Bits) (j k : Nat) (h : k≤pulses a p j) :
    let y := steps (boot a p) (62+12*k)
    Meter.State y (ray j) (pulses a p j-k) (control a p j) ∧
    drop y (ray j)=feed a j ∧ read a p j k=decide (k=pulses a p j) := by
  obtain ⟨g,d⟩ := before a p j
  have b : Meter.State (steps (boot a p) 62) (ray j) (k+(pulses a p j-k)) (control a p j) := by
    rwa [Nat.add_sub_of_le h]
  have f := b.delay
  have e := b.initial.split.1.stock d (stable a j)
  rw [←steps_add] at e f
  refine ⟨f,e,?_⟩
  rw [ready a j] at e
  have u := f.zero (by unfold ray;omega) ((a j).key.open e)
  have r : atTime (boot a p) ((62+12*k)+15) (ray j+10)=decide (k=pulses a p j) := by
    rw [run_eq,steps_add]
    simp only [show k=pulses a p j ↔ pulses a p j-k=0 by omega]
    exact u
  simp only [atTime,Cascade.frame,Int.zero_add] at r
  rw [show 62+12*k+15=77+12*k by omega,
      show (↑(77+12*k:Nat)-↑(ray j+10:Nat):Int)= -41+12*(k:Int)-87726*(j:Int) by
        unfold ray;omega] at r
  exact r

theorem first (a : Script) (p : Bits) (j : Nat) :
    (∀k<pulses a p j, read a p j k=false) ∧ read a p j (pulses a p j)=true := by
  constructor
  · intro k h
    rw [(arrival a p j k (by omega)).2.2,decide_eq_false (by omega)]
  rw [(arrival a p j _ (Nat.le_refl _)).2.2,decide_eq_true (by rfl)]

theorem tick (a : Script) (p : Bits) (j : Nat) (h : 0≤balance a p j) :
    let y := steps (boot a p) (62+61308*j)
    Meter.State y (ray j) (balance a p j).toNat (control a p j) ∧
    drop y (ray j)=(a j).pack (feed a (j+1)) ∧
    Rule30.run (board a p) (77+61308*j) (-41-26418*(j:Int))=decide (balance a p j=0) := by
  have z := arrival a p j (5109*j) (by unfold balance at h;omega)
  dsimp only [read] at z
  rw [show 12*(5109*j)=61308*j by omega,
    show pulses a p j-5109*j=(balance a p j).toNat by unfold balance;omega,
    show (-41+12*↑(5109*j:Nat)-87726*↑j:Int)= -41-26418*(j:Int) by omega,
    ready a j] at z
  simp only [show 5109*j=pulses a p j ↔ balance a p j=0 by unfold balance;omega] at z
  exact z

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
