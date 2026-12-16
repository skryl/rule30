import Rule30.CanalBallotPendingCode

/-! Initial substrate, one optional change at the returned head,
and one at the ensuing decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Screen (Seen)
set_option Elab.async false
set_option maxRecDepth 6400

def board (b : Int) (p q c : Bool) : Row := fun j =>
  if j=b+9 then c else Junction.board b p q j
def Seed (x : Row) (b : Int) (p q c : Bool) := ∀j≤b+530,x j=board b p q c j

def branch (x : Row) (s : Int) (u : Bool) := Gate.switch (run x 53) (s+19) u
def decision (x : Row) (s : Int) (u : Bool) := run (branch x s u) 11
def remaining (x : Row) (s : Int) (u v : Bool) := Gate.switch (decision x s u) (s+27) v

def path (x : Row) (s : Int) (u v : Bool) (i : Nat) :=
  if i<53 then run x i else if i<64 then run (branch x s u) (i-53)
  else run (remaining x s u v) (i-64)

variable {x : Row} {b s : Int} {p q c u v : Bool} {t n z w k : Nat}

theorem direct (b : Int) (p q c : Bool) : Seed (board b p q c) b p q c := fun _ _ => rfl

set_option maxHeartbeats 14000000 in
private theorem table : ∀p q c : Bool,∀i : Fin 530,
    (data p q c).testBit i.val=(if i.val=8 then c else
      if i.val=0 then !p else if i.val=1 then q else
      ground 11 (532-i.val) ^^ decide (i.val=2 ∨ i.val=3 ∨ i.val=8 ∨ i.val=13)) :=
  by decide +kernel

theorem Seed.initial (h : Seed x b p q c) : Seen x b 11 530 (data p q c) := by
  constructor
  · intro i
    rw [h _ (by omega),board,if_neg (by omega),Junction.board,if_neg (by omega),
      if_neg (by omega),decide_eq_false (by omega),Bool.xor_false,Poll.seaLower]
  intro i l
  rw [table p q c ⟨i,l⟩,h _ (by omega),board,Junction.board,Poll.sea,
    show ((b-(b+1+↑i))%533).toNat=532-i by omega]
  simp only [show b+1+↑i=b+1 ↔ i=0 by omega,show b+1+↑i=b+2 ↔ i=1 by omega,
    show b+1+↑i=b+3 ↔ i=2 by omega,show b+1+↑i=b+4 ↔ i=3 by omega,
    show b+1+↑i=b+9 ↔ i=8 by omega,show b+1+↑i=b+14 ↔ i=13 by omega]

theorem Seed.begin (h : Seed x b p q c) : Gate.Match x (b-41) 571 12 (bank p q c) := by
  have r := Train.slide (r:=12) (w:=0xb43a3761b3) h.initial (by decide +kernel) (by decide)
  cases p <;> cases q <;> cases c <;> exact Junction.matchOf r

theorem Seed.one (h : Seed x b p q c) :
    trace x (b-41) 12 53 ∧ Gate.Match (run x 53) (b-41) 518 65 (firstWord p q c) :=
  h.begin.play (stageOne p q c).1 (by decide)

theorem Seed.edited (h : Seed x b p q c) (u : Bool) :
    Gate.Match (branch x (b-41) u) (b-41) 518 65 (prior p q c u) := by
  have r := h.one.2.edited 18 u
  rw [show b-41+1+↑(18:Nat)=b-41+19 by omega] at r
  exact r

theorem Seed.two (h : Seed x b p q c) (u : Bool) :
    trace (branch x (b-41) u) (b-41) 65 11 ∧
    Gate.Match (decision x (b-41) u) (b-41) 507 76 (secondWord p q c u) :=
  (h.edited u).play (stageTwo p q c u).1 (by decide)

theorem Seed.tail (h : Seed x b p q c) (u v : Bool) :
    Gate.Match (remaining x (b-41) u v) (b-41) 507 76 (Pending.tail p q c u v) := by
  have r := (h.two u).2.edited 26 v
  rw [show b-41+1+↑(26:Nat)=b-41+27 by omega] at r
  exact r

theorem Seed.cause (h : Seed x b p q c) (u : Bool) :
    run x 53 (b-22)=bit p q ∧ run x 53 (b+5)=(!wait p q c) ∧
    decision x (b-41) u (b-14)=(!active p q c u false) := by
  rw [show b-22=b-41+1+↑(18:Nat) by omega,show b+5=b-41+1+↑(45:Nat) by omega,
      show b-14=b-41+1+↑(26:Nat) by omega,h.one.2.read (by decide),
      h.one.2.read (by decide),(h.two u).2.read (by decide)]
  exact ⟨(stageOne p q c).2.1,(stageOne p q c).2.2,(stageTwo p q c u).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
