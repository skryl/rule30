import Rule30.CyclicBankPairs

/-! In the source, the second complete pass is periodic. An empty second
tape is equivalent to halting. Global emptiness of a list of receiver
outputs does not by itself give a fixed local detector. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

open CTS

abbrev Stops (c : Config program) := Halts next halted c

theorem absorb {c : Config program} (h : halted c) (n : Nat) : move c n=c := by
  have q : next c=c := by rw [CTS.next,show c.tape=[] from h]
  induction n with
  | zero => rfl
  | succ n ih =>
    change move (next c) n=c
    rw [q,ih]

theorem shift (c : Config program) (n : Nat) : Stops c ↔ Stops (move c n) := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    change halted (move (move c n) m)
    rw [←move.join,Nat.add_comm,move.join,absorb h]
    exact h
  rintro ⟨m,h⟩
  refine ⟨n+m,?_⟩
  change halted (move c (n+m))
  rw [move.join]
  exact h

theorem cycle (w : List Bool) (c : move (beginTape w) w.length=beginTape w) :
    Stops (beginTape w) ↔ w=[] := by
  constructor
  · rintro ⟨n,h⟩
    by_cases d : w=[]
    · exact d
    have r (k : Nat) : move (beginTape w) (w.length*k)=beginTape w := by
      induction k with
      | zero => rw [Nat.mul_zero];rfl
      | succ k ih => rw [Nat.mul_succ,move.join,ih,c]
    have pos : 0<w.length := by cases w <;> simp_all
    have l : n≤w.length*n := Nat.le_mul_of_pos_left n pos
    have e := absorb h (w.length*n-n)
    change move (move (beginTape w) n) _=_ at e
    rw [←move.join,Nat.add_sub_of_le l,r] at e
    change halted (beginTape w)
    rw [e]
    exact h
  intro d;subst w
  exact ⟨0,rfl⟩

theorem haltTest (w : List Bool) (a b : List Bool)
    (u : move (beginTape w) w.length=beginTape a)
    (v : move (beginTape a) a.length=beginTape b)
    (r : move (beginTape b) b.length=beginTape b) :
    Stops (beginTape w) ↔ b=[] := by
  rw [shift _ w.length,u,shift _ a.length,v,cycle b r]

theorem stops (w : List Record) :
    Stops (beginTape (source w)) ↔ w.flatMap again=[] :=
  haltTest _ _ _ (firstRound w) (secondRound w) (constantRound w)

theorem arbitrary.stops (w : List Bool) (even : w.length%2=0) :
    Stops (beginTape w) ↔ (compile w).flatMap again=[] :=
  haltTest _ _ _ (arbitraryFirst w even) (secondRound _) (constantRound _)

end Rule30.CyclicBank
