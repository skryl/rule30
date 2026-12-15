import Rule30.QuickStopLoopbackCode

/-! The ordinary orbit repeats indefinitely. Each comparison changes one cell once. -/
namespace Rule30.Quick.Stop.Free.Port.Loopback

variable {x : Row} {a : Bool}

theorem Write.renew (p : Write x) (k : Nat) : Write (run x (22*k)) := by
  induction k with
  | zero => exact p
  | succ k h =>
    rw [Nat.mul_succ,run_add,show 22=11+11 by decide,run_add]
    exact h.fill.pop

theorem repeatAt (a : Bool) (k : Nat) :
    Write (run (encoding.row [a,true]) (11+22*k)) ∧
    Both (run (encoding.row [a,true]) (22+22*k)) := by
  rw [encoded,run_add]
  have u := (startTwo a true).keep.renew k
  rw [show 22+22*k=11+22*k+11 by omega,run_add,run_add]
  exact ⟨u,u.fill⟩

theorem active (a : Bool) :
    ∀ t,run (encoding.row [a,true]) t 3=idle t := by
  intro t
  rw [encoded]
  have h := startTwo a true
  by_cases u : t<11
  · exact h.1.armed.through (k:=1) (by
      intro i l;rw [show i=0 by omega];exact h.1.wait) (by omega)
  have q := h.keep.1.running.1 (t-11)
  rw [←run_add,show 11+(t-11)=t by omega,idle,show (t-11)%11=t%11 by omega] at q
  exact q

def response (x : Row) (u : Nat) :=
  (∀ t<u,run x t 3=idle t) ∧ run x u 3=true ∧ idle u=false ∧ ∀ t,reports x t ↔ t=u

theorem Last.response (p : Last x a) : response x 32 := by
  have v := p.1.break_at (k:=0)
    ⟨by change decide (delay x≠0)=true;rw [p.2.2.2.2];decide,fun _ e => by omega⟩
  have c : arrival x 0=32 := by change 11*(0+delay x)+10=32;rw [p.2.2.2.2]
  rw [c] at v
  exact ⟨v.1,((v.2.1 32).mpr rfl).2.2.2.2.2,by decide,v.2.1⟩

theorem Write.control (p : Write x) :
    tape x=[true] ∧ tape (run x 11)=[true,true] ∧
    tape (invert x)=[false] ∧ tape (run (invert x) 11)=[] ∧
    tape (slot x)=[true] ∧ tape (run (slot x) 11)=[] ∧
    response (invert x) 32 ∧ response (slot x) 32 :=
  ⟨p.read.1,p.fill.read.1,p.remove.read,p.remove.pop.read,p.noRule.read,p.noRule.pop.read,
    p.remove.response,p.noRule.response⟩

theorem Both.control (p : Both x) :
    tape x=[true,true] ∧ tape (run x 11)=[true] ∧
    tape (switch x)=[true,false] ∧ tape (run (switch x) 11)=[false] ∧
    tape (run (switch x) 22)=[] ∧ response (switch x) 43 := by
  have e : ended (config false [true,false]) 2 := by
    refine ⟨?_,rfl⟩
    intro j l
    rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> intro d <;> cases d
  obtain ⟨u,v,q,_⟩ := (Rel.fewer p).breakAt e
  refine ⟨p.read.1,p.pop.read.1,p.fewer.1,p.delete.read,?_,u,v.1,v.2,q⟩
  rw [show 22=11+11 by decide,run_add]
  exact p.delete.pop.read

theorem readBack (p : Both x) :
    x 23=false ∧ run x 11 22=true ∧ switch x 23=true ∧ run (switch x) 11 22=false ∧
    run x 22 23=false ∧ run (invert (run x 11)) 11 18=false := by
  have h := (bits x).2.2.1
  rw [p.2] at h
  have g := (bits (run x 11)).2.1
  rw [p.pop.2] at g
  have z := (bits (run (run x 11) 11)).2.2.1
  rw [p.pop.fill.2] at z
  rw [←run_add] at z
  exact ⟨h,g,by rw [switch,h];rfl,p.delete.2.2.1,z,p.pop.remove.pop.2.1⟩

end Rule30.Quick.Stop.Free.Port.Loopback
