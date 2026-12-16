import Rule30.QueueDialDockResult

/-! Changing one and the same generated head vetoes both outputs.
Every later eastern moving row still agrees with the corresponding
Dual diagnostic fork. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Ruler (frame)

def after (v : Bits) (t : Nat) : Row :=
  fun i => frame (switch v 35) t (d v+25+i)

variable (v : Bits)

theorem splice (t : Nat) (i : Int) (h : 1≤i) :
    after v t i=frame (Dual.fork v) t i := by
  induction t generalizing i with
  | zero =>
    have p := preserved v (timer v) i h
    rw [view,frame,show shift v+i+↑(timer v)=d v+25+i by unfold shift;omega] at p
    rw [after,Ruler.origin,Ruler.origin,Dual.fork,Dual.flip,Dual.earlyRow,←timing]
    simp only [switch,target,show d v+25+i=d v+25+↑(35:Nat) ↔ i=35 by omega,p]
  | succ t ih =>
    rw [after,HeadPilot.tick,HeadPilot.tick,
      show d v+25+i+1=d v+25+(i+1) by omega,show d v+25+i+2=d v+25+(i+2) by omega]
    change localRule (after v t i) (after v t (i+1)) (after v t (i+2))=_
    rw [ih i h,ih (i+1) (by omega),ih (i+2) (by omega)]

theorem sameFork (t : Nat) :
    Dual.strobe (after v t)=Dual.strobe (frame (Dual.fork v) t) ∧
    Dual.alarm (after v t)=Dual.alarm (frame (Dual.fork v) t) := by
  have h := Dual.untouched (x:=after v t) (y:=frame (Dual.fork v) t)
    (fun i l _ _ _ _ => splice v t i l)
  have p : Dual.strobe (after v t)=Dual.strobe (frame (Dual.fork v) t) := by
    rw [Dual.strobe,Dual.strobe,h.1,h.2,splice _ _ _ (by decide)]
  exact ⟨p,by rw [Dual.alarm,Dual.alarm,p,Dual.result,Dual.result,
    splice _ _ _ (by decide),splice _ _ _ (by decide),splice _ _ _ (by decide),
    splice _ _ _ (by decide)]⟩

theorem headVeto (h : v.c=true) (l : v.a≠v.b) :
    Crossing.read (initial v) ∧ Dual.alarm (view v (frame (initial v) (timer v)))=true ∧
    (∀t,¬(column v 35 t=false ∧ column v 35 (t+1)=false ∧ column v 35 (t+2)=false)) ∧
    Dual.strobe (after v 0)=false ∧ Dual.strobe (after v Dual.delay)=true ∧
    (∀t≤Dual.delay,Dual.alarm (after v t)=false) := by
  have b : veto v 35 := Or.inl ⟨rfl,h,l⟩
  have q := vetoed v 35 b
  have p : Branch.date v=timer v := by rw [Branch.date,Branch.bump,h,if_pos rfl,Nat.add_zero,timing]
  have c : timer v<Common.cycle := by rw [timing];exact Nat.lt_trans (Dual.dates v).1 (Dual.dates v).2
  refine ⟨q.1,?_,q.2,?_,?_,?_⟩
  · rw [(same v _).2,Dual.output,p,Tri.verdict]
    exact ⟨Nat.mod_eq_of_lt c,(lock v 35 b).1⟩
  · rw [(sameFork v 0).1,Ruler.origin,(Dual.switches v).1,h];rfl
  · rw [(sameFork v _).1,(Dual.switches v).2.2,h]
  intro t e
  rw [(sameFork v t).2,←Bool.not_eq_true]
  intro g
  have a := (Tri.verdict _).mp ((Dual.alternate v).2.2.mp ⟨t,e,g⟩)
  rcases v with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp at h l <;> revert a <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
