import Rule30.QuickStopTripletContact

/-! The old third bit reaches the head before the generated 01. A diagnostic veto saves two full cycles. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def response (x : Row) (u : Nat) :=
  (∀ t<u,run x t 3=idle t) ∧ run x u 3=true ∧ idle u=false ∧ ∀ t,reports x t ↔ t=u

variable {x : Row} {s : Cfg} {k : Nat} {u v : Bool}

theorem Rel.alarm (h : Rel s x) (e : ended s k) : response x (11*k+21) :=
  ⟨(h.breakAt e).1,(h.breakAt e).2.1.1,(h.breakAt e).2.1.2,(h.breakAt e).2.2.1⟩

theorem single (v : Bool) : ended (config false [v]) 1 := by
  constructor
  · intro i l
    rw [show i=0 by omega]
    intro e
    cases e
  cases v <;> rfl

theorem Suppress.alarm (p : Suppress x u v) :
    tape (run x 11)=[v] ∧ tape (run x 22)=[] ∧ response x 43 := by
  have r := p.2.2.2
  have f := r.finish (single v)
  have g : First (trial x) 3 := by
    refine ⟨?_,?_⟩
    · rw [trial,show 11*3=11+11*(1+1) by decide,run_add]
      exact f.1
    intro i l
    cases i with
    | zero => exact p.1.2
    | succ i =>
      rw [trial,Nat.mul_succ,Nat.add_comm,run_add]
      exact f.2 _ (by omega)
  have y := p.1.1.loss g
  refine ⟨r.read,?_,y.2.2,y.1,y.2.1,fun _ => p.1.1.word g⟩
  rw [show 22=11+11 by decide,run_add]
  exact (r.atCommand (single v).1).trans (single v).2

theorem rotate (a b c : Bool) :
    tape (run (row [a,b,c]) 11)=[b,c] ∧
    append (run (row [a,b,c]) 11)=b ∧
    tape (run (row [a,b,c]) 22)=(if b then [c,false,true] else [c]) := by
  have h : Rel (config false [a,b,c]) (row [a,b,c]) := start (by simp)
  have s := h.step (by intro e;cases e)
  have p : CTS.next (config false [a,b,c])=config true [b,c] := by cases a <;> rfl
  rw [p] at s
  have d : ¬ CTS.halted (config true [b,c]) := by intro e;cases e
  refine ⟨s.read,?_,?_⟩
  · rw [s.appended d]
    cases b <;> rfl
  rw [show 22=11+11 by decide,run_add,(s.step d).read]
  cases b <;> rfl

theorem issued (a c : Bool) :
    tape (run (row [a,true,c]) 33)=[false,true] ∧
    tape (run (row [a,true,c]) 44)=[true] ∧
    tape (run (row [a,true,c]) 55)=[] ∧ response (row [a,true,c]) 76 := by
  have h : Rel (config false [a,true,c]) (row [a,true,c]) := start (by simp)
  have e : ended (config false [a,true,c]) 5 := by
    constructor
    · intro i l
      rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with h|h|h|h|h <;>
        subst i <;> cases a <;> cases c <;> intro d <;> cases d
    cases a <;> cases c <;> rfl
  refine ⟨?_,?_,(h.atCommand e.1).trans e.2,h.alarm e⟩
  · refine (h.atCommand (k:=3) (fun j v => e.1 _ (by omega))).trans ?_
    cases a <;> cases c <;> rfl
  · refine (h.atCommand (k:=4) (fun j v => e.1 _ (by omega))).trans ?_
    cases a <;> cases c <;> rfl

theorem renew (a : Bool) (k : Nat) :
    Write (run (row [a,true]) (11+22*k)) ∧ Drop (run (row [a,true]) (22+22*k)) := by
  have f : Write (run (row [a,true]) (11+22*k)) := by
    induction k with
    | zero => exact pairLive a
    | succ k h =>
      rw [Nat.mul_succ,←Nat.add_assoc,run_add,show 22=11+11 by decide,run_add]
      exact h.fill.pop
  refine ⟨f,?_⟩
  rw [show 22+22*k=11+22*k+11 by omega,run_add]
  exact f.fill

end Rule30.Quick.Stop.Free.Port.Triplet
