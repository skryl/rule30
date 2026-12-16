import Rule30.CanalBallotJunctionLogic
import Rule30.CanalBallotJunctionCode

/-! Two independent data cells and four fixed defects on the
ordinary phase-11 background. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Screen (Seen)
set_option Elab.async false
set_option maxRecDepth 6200

def board (b : Int) (p q : Bool) : Row := fun j =>
  if j=b+1 then !p else if j=b+2 then q else
  Poll.sea b 11 j ^^ decide (j=b+3 ∨ j=b+4 ∨ j=b+9 ∨ j=b+14)

def Seed (x : Row) (b : Int) (p q : Bool) := ∀j≤b+410,x j=board b p q j

def branch (x : Row) (s : Int) (e : Bool) := Gate.switch (run x 14) (s+34) e
def prior (x : Row) (s : Int) (e : Bool) := run (branch x s e) 19
def remaining (x : Row) (s : Int) (e u v : Bool) := Repair.lastRow (prior x s e) s u v

def path (x : Row) (s : Int) (e u v : Bool) (i : Nat) :=
  if i<14 then run x i else if i<33 then run (branch x s e) (i-14)
  else Repair.path (prior x s e) s u v (i-33)

variable {x : Row} {b s : Int} {p q e u v : Bool} {t n z w k : Nat}

theorem direct (b : Int) (p q : Bool) : Seed (board b p q) b p q := fun _ _ => rfl

theorem matchOf (h : Seen x s t n z) : Gate.Match x s n t z := by
  intro i l
  by_cases a : i≤s
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i=s-↑j := ⟨(s-i).toNat,by omega⟩
    rw [h.1,lower]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=s+1+↑j := ⟨(i-s-1).toNat,by omega⟩
  rw [upper,Train.low h (by omega)]

theorem seenOf (h : Gate.Match x s n t z) : Seen x s t n z :=
  ⟨fun i => by rw [h _ (by omega),lower],fun _ l => (h.read l).symm⟩

theorem low (h : Gate.Match x s n t z) (l : k≤n) (r : z%2^k=w) :
    Seen x s t k w := by
  refine ⟨(seenOf h).1,fun i a => ?_⟩
  rw [←r,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,h.read (by omega)]

set_option maxHeartbeats 4500000 in
private theorem table : ∀p q : Bool,∀i : Fin 410,
    (data p q).testBit i.val=(if i.val=0 then !p else if i.val=1 then q else
      ground 11 (532-i.val) ^^ decide (i.val=2 ∨ i.val=3 ∨ i.val=8 ∨ i.val=13)) :=
  by decide +kernel

theorem Seed.initial (h : Seed x b p q) : Seen x b 11 410 (data p q) := by
  constructor
  · intro i
    rw [h _ (by omega),board,if_neg (by omega),if_neg (by omega),
      decide_eq_false (by omega),Bool.xor_false,Poll.seaLower]
  intro i l
  rw [table p q ⟨i,l⟩,h _ (by omega),board,Poll.sea,
    show ((b-(b+1+↑i))%533).toNat=532-i by omega]
  simp only [show b+1+↑i=b+1 ↔ i=0 by omega,show b+1+↑i=b+2 ↔ i=1 by omega,
    show b+1+↑i=b+3 ↔ i=2 by omega,show b+1+↑i=b+4 ↔ i=3 by omega,
    show b+1+↑i=b+9 ↔ i=8 by omega,show b+1+↑i=b+14 ↔ i=13 by omega]

theorem Seed.begin (h : Seed x b p q) : Gate.Match x (b-41) 451 12 (bank p q) := by
  have r := Train.slide (r:=12) (w:=0xb43a3761b3) h.initial (by decide +kernel) (by decide)
  cases p <;> cases q <;> exact matchOf r

theorem Seed.one (h : Seed x b p q) :
    trace x (b-41) 12 14 ∧ Gate.Match (run x 14) (b-41) 437 26 (first p q) :=
  h.begin.play (stageOne p q).1 (by decide)

theorem Seed.two (h : Seed x b p q) (e : Bool) :
    trace (branch x (b-41) e) (b-41) 26 19 ∧
    Gate.Match (prior x (b-41) e) (b-41) 418 45 (second p q e) := by
  have r := h.one.2.edited 33 e
  rw [show b-41+1+↑(33:Nat)=b-41+34 by omega] at r
  exact r.play (stageTwo p q e).1 (by decide)

theorem Seed.three (h : Seed x b p q) (e u : Bool) :
    trace (Repair.firstRow (prior x (b-41) e) (b-41) u) (b-41) 45 20 ∧
    Gate.Match (run (Repair.firstRow (prior x (b-41) e) (b-41) u) 20)
      (b-41) 398 65 (third p q e u) := by
  have r := (h.two e).2.edited 25 u
  rw [show b-41+1+↑(25:Nat)=b-41+26 by omega] at r
  exact r.play (stageThree p q e u).1 (by decide)

theorem Seed.tail (h : Seed x b p q) (e u v : Bool) :
    Gate.Match (remaining x (b-41) e u v) (b-41) 398 65 (Junction.tail p q e u v) := by
  have r := (h.three e u).2.edited 18 v
  rw [show b-41+1+↑(18:Nat)=b-41+19 by omega] at r
  exact r

theorem Seed.west (h : Seed x b p q) (e u v : Bool) :
    Gate.Match (remaining x (b-41) e u v) (b-164) 521 68 (ready (Junction.tail p q e u v)) := by
  have r := Train.slide (r:=66) (w:=0xf3f95bdee6) (seenOf (h.tail e u v))
    (by decide +kernel) (by decide)
  have g := Train.slide (r:=67) (w:=0x11c0f48423a) r (by decide +kernel) (by decide)
  have z := Train.slide (r:=68) (w:=0x1a6117ce74a) g (by decide +kernel) (by decide)
  rw [show b-41-41-41-41=b-164 by omega] at z
  exact matchOf z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
