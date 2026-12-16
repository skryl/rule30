import Rule30.DoubleRelayBobbinTrackPulseSlotGate

/-! A sliding test of five raw readings. Its middle three samples
are a marker. Each outer zero excludes a companion eight ticks away. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

def wake (v : Nat → Bool) (s : Nat) :=
  v s=false ∧ v (s+8)=true ∧ v (s+9)=true ∧ v (s+10)=false ∧ v (s+16)=false

def column (X : Nat → Row) (t : Nat) := X t 2

theorem center {X : Nat → Row} {s : Nat} :
    wake (column X) s ↔ X s 2=false ∧ Plan.mark X (s+8) ∧ X (s+8+8) 2=false := by
  simp only [wake,column,Plan.mark,and_assoc,Nat.add_assoc]

private theorem guard (q : Pair) (o : Option Bool) (u : o.getD q.1=true) (v : q.2=true) :
    (coil q o 70).testBit 1=false := by
  rcases q with ⟨a,b⟩
  cases o with
  | none => cases a <;> cases b <;> first | contradiction | decide +kernel
  | some c => cases a <;> cases b <;> cases c <;> first | contradiction | decide +kernel

variable {w : Stock} {x : Row} {n : Nat} {q : Pair}
variable (g : (plan w).Installed x) (f : Edits)
include g

theorem sound (s : Nat) (h : wake (column (trace w x f)) s) :
    ∃i p,w i=some p ∧ s=start i+70 ∧ (f i).getD p.1=true ∧ p.2=true := by
  obtain ⟨u,m,v⟩ := center.mp h
  have r : Plan.first (trace w x f) (s+8) := by
    refine ⟨m,?_⟩
    intro t e z
    have a : t=s := by omega
    subst t
    exact Bool.false_ne_true (u.symm.trans z.1)
  have y := ((follows _ _ f).opening g _).mp r
  obtain ⟨i,p,k,l,o,e⟩ := (ask w _).mp y
  rw [e,decision g f l o,Bool.not_eq_false',Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_iff] at v
  exact ⟨i,p,l,by have := v.1.1;omega,v.1.2,v.2⟩

theorem complete (a : w n=some q) (u : (f n).getD q.1=true) (v : q.2=true) :
    wake (column (trace w x f)) (start n+70) := by
  rw [center,Nat.add_assoc,show 70+8=78 by decide]
  have z : port q 78 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨(known g f a 70 (by decide) 1 (by decide)).symm.trans (guard q (f n) u v),
    ((follows w x f).announcement g _).mpr (Or.inl (issue a z)),?_⟩
  rw [decision g f a z,u,v]
  rfl

theorem alarms (s : Nat) : wake (column (trace w x f)) s ↔
    ∃i p,w i=some p ∧ s=500*i+480 ∧ (f i).getD p.1=true ∧ p.2=true := by
  constructor
  · intro h
    obtain ⟨i,p,l,e,u,v⟩ := sound g f s h
    exact ⟨i,p,l,by unfold start at e;omega,u,v⟩
  rintro ⟨i,p,l,e,u,v⟩
  rw [show s=start i+70 by unfold start;omega]
  exact complete g f l u v

theorem physical (s : Nat) : wake (column (run x)) s ↔
    ∃i,w i=some (true,true) ∧ s=500*i+480 := by
  rw [←ordinary w x,alarms g]
  constructor
  · rintro ⟨i,⟨a,b⟩,l,e,u,v⟩
    change a=true at u
    change b=true at v
    exact ⟨i,by rw [u,v] at l; exact l,e⟩
  rintro ⟨i,l,e⟩
  exact ⟨i,_,l,e,rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
