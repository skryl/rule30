import Rule30.TwoSixValveRelayStep

/-!
A one-cell intervention is followed by arbitrarily many ordinary
instructions on the resulting physical row. A later intervention
uses the same contact rule. No reinstallation is necessary.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)

variable {m : Nat} {s : Board} {p : Table m} {z : Entry m}

theorem unchanged (z : Entry m) : adjust z false=z := by
  obtain ⟨q,xs⟩ := z
  cases xs <;> rfl

theorem Live.next (h : Live s p z) :
    Live (ALU.dispatch s) p (Finite.step p z) := by
  have v := ((cycle h).feedback false).1
  rw [(cycle h).normal,Relay.next,unchanged] at v
  exact v

theorem Live.future (h : Live s p z) (n : Nat) :
    Live (iterateSource ALU.dispatch s n) p (iterateSource (Finite.step p) z n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Log.next_step,Log.next_step];exact ih.next

theorem Live.same (h : Live s p z) (n : Nat) :
    iterateSource ALU.dispatch s n=iterateSource Log.dispatch s n := by
  induction n with
  | zero => simp only [iterateSource]
  | succ n ih =>
    have f := h.future n
    rw [Log.next_step,Log.next_step,ALU.dispatch_eq f.ready f.head,
      Valve.dispatch_eq f.ready f.head,ih]

theorem Live.physical (h : Live s p z) (n : Nat) :
    iterateSource ALU.dispatch s n=s.after (Log.time s n) ∧ Log.time s n<Log.time s (n+1) :=
  ⟨(h.same n).trans (h.ready.physical n),h.ready.later n⟩

theorem Live.trajectory {u : Ray.State m} (h : Live s p z)
    (g : Finite.view z=Six.encode u) (n : Nat) :
    let v := iterateSource ALU.dispatch s n
    let a := iterateSource (Two.step p) u n
    let w := Log.current v (Ray.ROM.length m) m
    Head v ∧ Log.arity v=m ∧ Ray.ROM.decode v.read m=p ∧
      Finite.view w=Six.encode a ∧ (Log.halt v ↔ Two.stopped p a) ∧
      (signal v m).row (-2)=Valve.value a (Ray.selects (p a.pc)) := by
  have f := h.future n
  have t := (Finite.trajectory p z n).1
  rw [g,Six.trajectory] at t
  dsimp only
  rw [f.ready.data.read,f.ready.halt,reading f.ready f.head]
  refine ⟨f.head,f.ready.arity,f.ready.table,t,?_⟩
  simp only [Finite.view,Six.encode,State.mk.injEq] at t
  rw [Finite.stopped,t.1,t.2,register]
  exact ⟨Iff.rfl,rfl⟩

theorem Live.repeat (h : Live s p z) (edits : List Bool) :
    Live (edits.foldl step s) p (edits.foldl (Relay.next p) z) := by
  induction edits generalizing s z with
  | nil => exact h
  | cons e rest ih => exact ih ((cycle h).feedback e).1

variable (p : Table m) (c : Ray.State m) (n : Nat)

def clock (s : Board) := ((station s).out.row.width-s.width)/2

theorem Live.clock_eq (h : Live s p z) :
    0<clock s ∧ (station s).out.row=s.after (clock s) := by
  obtain ⟨k,a,b⟩ := (cycle h).before
  rw [clock,b]
  simp only [Board.after,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨a,trivial⟩

theorem physical (p : Table m) (c : Ray.State m) (n : Nat) :
    let s := here p c n
    (station s).out.row=(install (Log.input p c)).after (date p c n+clock s) ∧
      date p c n<date p c n+clock s ∧ date p c n+clock s<date p c (n+1) := by
  have h : Live (here p c n) p _ := ⟨ready p c n,available p c n⟩
  obtain ⟨l,e⟩ := h.clock_eq
  refine ⟨by rw [e,←Log.after_add];rfl,Nat.lt_add_of_pos_right l,?_⟩
  obtain ⟨j,b,a⟩ := ((cycle h).feedback false).2
  rw [(cycle h).normal,ALU.advance,show (station (here p c n)).out.input false=
    (station (here p c n)).out.row from rfl,e] at a
  have u := congrArg Board.width a
  simp only [here,Board.after] at u ⊢
  omega

end Rule30.Two.Six.Valve.Relay
