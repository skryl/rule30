import Rule30.WatchHeadCanalTripleMoves

/-! A single separation for all eight inputs places every positive
alarm strictly inside its first marked command. Both the earlier
append length and the gap to the first candidate can be arbitrarily
large. The local packet itself is issued in advance. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple

def deadline (h : Nat) := 180+129*span h

variable (h : Nat) (a b c : Bool)

theorem window :
    32*age h b<deadline h ∧ deadline h<32*costA h true ∧
    deadline h<32*(age h b+costC h b true) := by
  have q := grows h
  have e : 512≤2^(9+3*(out h b).length) :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 9≤9+3*(out h b).length)
  have v := Nat.mul_le_mul_right (6+8*weight h) e
  unfold deadline span age costA costB costC
  simp only [if_true]
  split <;> omega

theorem unbounded :
    65536*(h+1)≤32*age h true ∧ 180<32*age h false := by
  have e := grows h
  simp [age,costB]
  omega

theorem whenFirst :
    let x := sender (span h) true b c
    x.Mark 2 0 (x.row 0) ∧ Watched.Control.First x.x (deadline h) ∧
    ∀ d, x.RawMove (Fast.shape (prog h)) (x.row 0) d → deadline h<x.P*d := by
  intro x
  have a := commandA h (span h) true b c
  refine ⟨a.1.mpr rfl,fires (first _ true b c (.inl rfl) (span h)).1,?_⟩
  intro d q
  rw [(a.2 d).mp q]
  exact (window h b).2.1

theorem whenLast :
    let x := sender (span h) false b true
    ¬x.Mark 2 0 (x.row 0) ∧ ¬x.Mark 2 0 (x.row 3) ∧
    x.Mark 2 0 (x.row (age h b)) ∧
    Watched.Control.First x.x (deadline h) ∧
    x.P*age h b<deadline h ∧
    ∀ d, x.RawMove (Fast.shape (prog h)) (x.row (age h b)) d →
      deadline h<x.P*(age h b+d) := by
  intro x
  have q := commandC h (span h) b true
  have u := window h b
  refine ⟨mt (commandA h (span h) false b true).1.mp (by decide),
    (markedMiddle h (span h) b true).2.2.1,q.2.2.1.mpr rfl,
    fires (first _ false b true (.inr rfl) (span h)).1,u.1,?_⟩
  intro d f
  rw [(q.2.2.2 d).mp f]
  exact u.2.2

theorem allInputs :
    let x := (code (span h)).row (tape a b c)
    (Watched.alarm.eventually x ↔ marked h a b c) ∧
    (marked h a b c → Watched.Control.First x (deadline h)) ∧
    (¬marked h a b c → ∀ i, ¬Watched.alarm.fires (run x i)) := by
  refine ⟨exact h (span h) a b c,?_,?_⟩
  · rw [placed,sourceVerdict]
    intro g
    exact fires (first _ a b c g (span h)).1
  intro q i e
  exact q ((exact h (span h) a b c).mp ⟨i,e⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
