import Rule30.QuickStopCadenceInputs

/-! Both conditional inputs reach site 30 on their scheduled
visits. The previous four-column readout applies to the whole tape. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Independent

open Triplet (Word Cfg before)

variable {x : Row} {w : Word} {j : Nat}

theorem locate (r : Rel 9 (start w) x) (u : before (start w) j) :
    run x (atTime j)=port (stateAt w j) (run x (22*j)) ∧
    phase (stateAt w j)=decide (j%2=1) := by
  have h := r.phaseAt u
  change phase (stateAt w j)=(false ^^ decide (j%2=1)) at h
  rw [Bool.false_xor] at h
  exact ⟨by rw [atTime,run_add,port,h],h⟩

theorem inspect (r : Rel 9 (start w) x) (u : before (start w) j) :
    let y := run x (atTime j)
    tape y=(stateAt w j).tape ∧ (empty y=true ↔ CTS.halted (stateAt w j)) ∧
    y 3=decide (j%2=1) := by
  obtain ⟨h,m⟩ := locate r u
  have t := r.visit u
  rw [h]
  exact ⟨t.reconstruct,t.empty,(pace t.warm _).trans m⟩

theorem progress (r : Rel 9 (start w) x) (u : before (start w) (j+1)) :
    let y := run x (atTime j)
    head y=(stateAt w j).tape.headD false ∧
    append y=Triplet.writing (stateAt w j) ∧ next y=run x (atTime (j+1)) ∧
    tape (next y)=(tape y).tail ++ if append y then [false,true] else [] := by
  have a : before (start w) j := fun i e => u i (by omega)
  have d := u j (by omega)
  have t := r.visit a
  have h := locate r a
  have e := (locate r u).1
  rw [stateAt,advanceState,Nat.mul_succ,run_add] at e
  rw [h.1,e]
  have p := t.arrive d
  exact ⟨p.1,p.2.1,p.2.2.2,t.update d⟩

theorem outputs (a b c d : Bool) :
    let x := board a b c d
    run x 3 31=a ∧ run x 30 30=b ∧ run x 47 31=c ∧ run x 74 30=d ∧
    append (run x 30)=b ∧ append (run x 74)=d := by
  have l := load a b c d
  have f := fourth a b c d
  have m (j : Nat) (h : j<4) :
      (if j%2=1 then run (board a b c d) (atTime j) 30
        else run (board a b c d) (atTime j) 31)=[a,b,c,d][j]'(by simpa using h) ∧
      append (run (board a b c d) (atTime j))=(decide (j%2=1) && [a,b,c,d][j]'(by simpa using h)) := by
    have u : before (start [a,b,c,d]) (j+1) := fun i e => f i (by omega)
    have g := progress l u
    have v := (inspect l (j:=j) (fun i e => f i (by omega))).2.2
    have p := (locate l (j:=j) (fun i e => f i (by omega))).2
    have y : (stateAt [a,b,c,d] j).tape.headD false=[a,b,c,d][j]'(by simpa using h) := by
      rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;>
        cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have q := g.1.trans y
    rw [head,v] at q
    refine ⟨by simpa using q,?_⟩
    rw [g.2.1,←p,←y]
    rfl
  exact ⟨(m 0 (by decide)).1,(m 1 (by decide)).1,(m 2 (by decide)).1,
    (m 3 (by decide)).1,(m 1 (by decide)).2,(m 3 (by decide)).2⟩

theorem stored (a b c d : Bool) :
    tape (run (board a b c d) 91)=
      (if b then [false,true] else []) ++ if d then [false,true] else [] := by
  have p := (inspect (load a b c d) (fourth a b c d)).1
  refine p.trans ?_
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Rule30.Quick.Stop.Free.Port.Cadence.Independent
