import Rule30.GridRevisitClockRailParityStream

/-!
Two raw observations expose the whole integer across an arbitrary
number of operations. On a designated ray the first missing high
counts pairs of units. Five ticks after that event the neighboring
ray holds the even predicate. Arithmetic in the machine uses the
marker itself, with no observation or intervention.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Stream
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

variable {x : Tape} {f : Program} {a b : Bool} {n i j q : Nat}

theorem raw_bit (h : Future x (n+2) (Turn.lead b)) :
    steps x 5 n=b := by
  have l : Turn.lead b=(digits "02210").reverse ++
      (if b then warm else Carry.cold) :: digits "212" := by cases b <;> rfl
  rw [l] at h
  have t := (future_cons.mp (Live.split h).2).1
  rw [Growth.decode] at t
  change Growth.triple (steps x 5 n) (steps x 5 (n+1))=(if b then warm else Carry.cold) at t
  cases b <;> cases q : steps x 5 n <;> cases p : steps x 5 (n+1) <;>
    rw [q,p] at t <;> first | rfl | contradiction

theorem marker (h : Primed x (n+2) pulse (15*i) (Turn.lead b)) :
    steps x (15*i+5) n=b := by rw [steps_add];exact raw_bit h.mark

def high (f : Program) (a : Bool) (j : Nat) := number f a j/2
def tick (j q : Nat) := time j+15*q
def highSite (j q : Nat) := (↑(tick j q):Int)-↑(ray j)+1
def lowSite (j q : Nat) := highSite j q+6

theorem pulse_read (h : safe f a j) (l : q≤high f a j) :
    Rule30.run (row (source f a)) (tick j q) (highSite j q)=(q != high f a j) := by
  have g := AndWave.exactFront (loop h).2.1
  have u : 2≤ray j := (loop h).1
  rw [show ray j=ray j-1+1 by omega] at g
  have e := forward_sample g l
  rw [run_eq,←steps_add,←run_eq] at e
  dsimp only [atTime,Cascade.frame] at e
  rw [Int.zero_add] at e
  rw [show highSite j q=↑(time j+15*q:Nat)-↑(ray j-1:Nat) by unfold highSite tick;omega]
  exact e

theorem parity_read (h : safe f a j) :
    let k := high f a j
    Rule30.run (row (source f a)) (tick j k+5) (lowSite j k)=even (number f a j) := by
  obtain ⟨u,g,_⟩ := loop h
  rw [show ray j=ray j-2+2 by omega] at g
  have e := marker g
  rw [←steps_add,←run_eq] at e
  dsimp only [atTime,Cascade.frame] at e
  rw [Int.zero_add] at e
  dsimp only
  rw [show lowSite j (high f a j)=↑(time j+(15*(number f a j/2)+5):Nat)-↑(ray j-2:Nat)
    by unfold lowSite highSite tick high;omega,tick,Nat.add_assoc]
  exact e

theorem exact (h : safe f a j) :
    let x := row (source f a)
    let k := high f a j
    (∀r,r<k → Rule30.run x (tick j r) (highSite j r)=true) ∧
    Rule30.run x (tick j k) (highSite j k)=false ∧
    number f a j=2*k+(!Rule30.run x (tick j k+5) (lowSite j k)).toNat := by
  dsimp only
  refine ⟨fun r l => (pulse_read h (Nat.le_of_lt l)).trans (bne_iff_ne.mpr (by omega)),
    (pulse_read h (Nat.le_refl _)).trans (bne_self_eq_false _),?_⟩
  have q := parity_read h
  dsimp only at q
  rw [q,high,even]
  rcases (show number f a j%2=0 ∨ number f a j%2=1 by omega) with e|e <;> simp [e] <;> omega

end Rule30.Grid.Revisit.ClockRail.Parity.Stream
