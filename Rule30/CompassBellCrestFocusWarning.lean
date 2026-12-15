import Rule30.CompassBellCrestFocusTable

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind

def read (x : Row) (b : Int) : Cell := (x (b+1),x (b+2),x (b+3),x (b+4),x (b+5))
def Start (x : Row) (b : Int) := Lower x b 0 ∧ ∃ v∈table 0,read x b=bits v.1
def State (x : Row) (b : Int) (t : Nat) (v : Nat × Nat) :=
  Lower x b t ∧ v∈table (t%13) ∧ read x b=bits v.1

variable {x : Row} {b : Int} {t : Nat} {v : Nat × Nat}

theorem State.ok (p : State x b t v) : good (t%13) v=true :=
  List.all_eq_true.mp (checked ⟨t%13,by omega⟩) _ p.2.1

theorem State.next (p : State x b t v) (e : ¬hit x b) :
    ∃ w,State (Rule30.step x) b (t+1) w ∧ (v.2=99 ∨ w.2<v.2) := by
  have f := p.ok
  have g : event (t%13) (bits v.1)=false := by
    rw [←p.2.2,event,show clock (t%13)=clock t by simp [clock],←p.1.current]
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact e h
  rw [good,Bool.and_eq_true,g,Bool.false_or,List.all_eq_true] at f
  obtain ⟨w,r,j⟩ := List.any_eq_true.mp (f.2 (x (b+6)) (by cases x (b+6) <;> simp))
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at j
  rw [show (t%13+1)%13=(t+1)%13 by omega] at r
  refine ⟨w,⟨p.1.next e,r,?_⟩,j.2⟩
  rw [j.1,←p.2.2,update,show clock (t%13)=clock t by simp [clock],←p.1.current]
  simp only [read,Rule30.step,show b+1-1=b by omega,
    show b+1+1=b+2 by omega,
    show b+2-1=b+1 by omega,
    show b+2+1=b+3 by omega,
    show b+3-1=b+2 by omega,
    show b+3+1=b+4 by omega,
    show b+4-1=b+3 by omega,
    show b+4+1=b+5 by omega,show b+5-1=b+4 by omega,
    show b+5+1=b+6 by omega]

theorem stateAt (p : Start x b) (s : ∀ i<t,¬hit (run x i) b) : ∃ v,State (run x t) b t v := by
  induction t with
  | zero =>
    obtain ⟨w,u,v⟩ := p.2
    exact ⟨w,p.1,u,v⟩
  | succ t ih =>
    obtain ⟨v,z⟩ := ih (fun i l => s _ (by omega))
    obtain ⟨w,g,_⟩ := z.next (s _ (by omega))
    exact ⟨w,g⟩

theorem State.forced (p : State x b t v) (l : v.2<99) :
    ∃ i≤v.2, hit (run x i) b := by
  induction k : v.2 using Nat.strongRecOn generalizing v x t with
  | ind k ih =>
    by_cases e : hit x b
    · exact ⟨0,Nat.zero_le _,e⟩
    obtain ⟨w,g,u⟩ := p.next e
    obtain ⟨i,r,q⟩ := ih w.2 (by omega) g (by omega) rfl
    exact ⟨1+i,by omega,by rw [run_add];exact q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
