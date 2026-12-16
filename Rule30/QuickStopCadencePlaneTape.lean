import Rule30.QuickStopCadencePlaneControl

/-! Six contacts of lookahead suffice for the whole queue. No command number is supplied to the decoder. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Word Cfg before)

variable {a b c d : Bool} {j n : Nat}

private theorem pad {s : Cfg} {x : Row} {u v : Nat}
    (r : Rel u s x) (l : u≤v) : Rel v s x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact r
  | succ k ih => exact ih.extend

private theorem base {s : Cfg} {x : Row} (r : Rel 0 s x) :
    read 0 (port s x)=s.tape := by
  rw [read]
  cases r with
  | done h p g =>
    rw [if_pos ((Rel.empty (.done (n:=0) h p g)).mpr h)]
    exact h.symm
  | loop p v =>
    rw [(v.read p).2.2,if_neg (by decide),marker v,pace v.1.primed,(transition _ _).2.2.1]
    rfl

theorem recoverTape (l : 6≤j+n) (u : before (start [a,b,c,d]) j) :
    read n (contact a b c d j)=(stateAt [a,b,c,d] j).tape := by
  induction n generalizing j with
  | zero =>
    have v := load a b c d
    have m := base (strip (pad v (v:=j) (by omega)) (live u))
    rw [contact,(Independent.locate v.extend.extend.extend (live u)).1,
      agree a b c d (by omega)]
    exact m
  | succ n ih =>
    rw [read]
    split
    next h => exact ((inspect u).1.mp h).symm
    next h =>
      have g := mt (inspect u).1.mpr h
      have q : before (start [a,b,c,d]) (j+1) := by
        intro i e
        rcases Nat.eq_or_lt_of_le (by omega : i≤j) with rfl|l
        · exact g
        exact u i l
      obtain ⟨m,r,w⟩ := progress q
      rw [w]
      simp only [ih (by omega) q,m,r,stateAt,advanceState]
      exact recover g

theorem readout (u : before (start [a,b,c,d]) j) :
    tape (contact a b c d j)=(stateAt [a,b,c,d] j).tape ∧
    (empty (contact a b c d j)=true ↔ CTS.halted (stateAt [a,b,c,d] j)) ∧
    contact a b c d j 3=decide (j%2=1) :=
  ⟨recoverTape (n:=6) (by omega) u,inspect u⟩

theorem update (u : before (start [a,b,c,d]) (j+1)) :
    tape (next (contact a b c d j))=(tape (contact a b c d j)).tail ++
      if append (contact a b c d j) then [false,true] else [] := by
  have h : before (start [a,b,c,d]) j := fun i l => u i (by omega)
  rw [(progress u).2.2,(readout u).1,(readout h).1,(progress u).2.1,stateAt,
    stateAt,advanceState]
  exact source (u j (by omega))

theorem stored (a b c d : Bool) :
    tape (run (board a b c d) 91)=
      (if b then [false,true] else []) ++ if d then [false,true] else [] := by
  refine (readout (fourth a b c d)).1.trans ?_
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
