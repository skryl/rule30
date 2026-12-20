import Rule30.LampStopBorrowToggleReadHit

/-!
A non-destructive conditional READ instruction. All commands take 288
ticks. The same fixed detector reports each READ of a high register
exactly once. Ordinary toggles can be used arbitrarily often without
causing a report.
-/
namespace Rule30.LampStop.Borrow.Toggle.Probe

inductive Op where
  | hold
  | flip
  | read
  deriving DecidableEq, Repr

abbrev Script := Nat → Op
def compile (g : Script) : Program := fun k =>
  (k%3==0 && g (k/3)==.read) || (k%3==1 && g (k/3)!=.hold)

def state (g : Script) (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => state g s n ^^ decide (g n=.flip)

def load (g : Script) (s : Bool) := board (compile g) s

theorem group (g : Script) (n : Nat) :
    compile g (3*n)=decide (g n=.read) ∧
    compile g (3*n+1)=decide (g n≠.hold) ∧ compile g (3*n+2)=false := by
  simp only [compile,show 3*n%3=0 by omega,show (3*n+1)%3=1 by omega,
    show (3*n+2)%3=2 by omega,show 3*n/3=n by omega,
    show (3*n+1)/3=n by omega,show (3*n+2)/3=n by omega]
  cases g n <;> decide

theorem adjacent (g : Script) (k : Nat) :
    compile g k=true ∧ compile g (k+1)=true ↔ ∃n,k=3*n ∧ g n=.read := by
  constructor
  · rintro ⟨p,q⟩
    let n := k/3
    have e : k=3*n ∨ k=3*n+1 ∨ k=3*n+2 := by unfold n;omega
    obtain ⟨a,_,b⟩ := group g n
    rcases e with z|z|z
    · rw [z,a,decide_eq_true_eq] at p
      exact ⟨n,z,p⟩
    · rw [z,show 3*n+1+1=3*n+2 by omega,b] at q
      contradiction
    rw [z,b] at p
    contradiction
  rintro ⟨n,rfl,x⟩
  obtain ⟨a,b,_⟩ := group g n
  rw [a,b,x];decide

theorem computes (g : Script) (s : Bool) (n : Nat) :
    value (compile g) s (3*n)=state g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,c⟩ := group g n
    rw [show 3*(n+1)=3*n+2+1 by omega,value,c,value,b,value,a,ih,state]
    cases g n <;> cases state g s n <;> rfl

variable {g : Script} {s : Bool} {x : Row}

theorem raw (h : Fits x (load g s)) (n : Nat) :
    run x (288*n) (-19)=state g s n := by
  unfold load at h
  rw [show 288*n=96*(3*n) by omega,register h,computes]

theorem preserves (h : Fits x (load g s)) (n : Nat) (r : g n=.read) :
    run x (288*(n+1)) (-19)=run x (288*n) (-19) := by
  rw [raw h,raw h,state,r]
  cases state g s n <;> rfl

theorem exact_time (h : Fits x (load g s)) (t : Nat) :
    detector.fires (run x t) ↔
      ∃n,t=288*n+96 ∧ g n=.read ∧ state g s n=true := by
  unfold load at h
  rw [match_time h]
  constructor
  · rintro ⟨k,q,a,b⟩
    obtain ⟨n,rfl,u⟩ := (adjacent g k).mp b
    exact ⟨n,by omega,u,by rwa [←computes]⟩
  rintro ⟨n,q,u,v⟩
  exact ⟨3*n,by omega,by rwa [computes],(adjacent _ _).mpr ⟨n,rfl,u⟩⟩

theorem physical (h : Fits x (load g s)) (t : Nat) :
    detector.fires (run x t) ↔
      ∃n,t=288*n+96 ∧ g n=.read ∧ run x (288*n) (-19)=true := by
  simp only [exact_time h,raw h]

theorem eventually (h : Fits x (load g s)) :
    detector.eventually x ↔ ∃n,g n=.read ∧ state g s n=true := by
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨n,_,e⟩ := (exact_time h t).mp v
    exact ⟨n,e⟩
  rintro ⟨n,u⟩
  exact ⟨_,(exact_time h _).mpr ⟨n,rfl,u⟩⟩

theorem periodic {n p : Nat} (l : 0<p) (a : ∀k,n≤k → g (k+p)=g k) :
    ∃b q : Nat,0<q ∧ b+q≤3^(288*(n+p)) ∧
      ∀i : Int,i≤ -48-↑b → ∀s r,load g s (i-↑q)=load g r i := by
  have k : ∀k,3*n≤k → compile g (k+3*p)=compile g k := by
    intro i f
    rw [compile,compile,show (i+3*p)%3=i%3 by omega,show (i+3*p)/3=i/3+p by omega,
      a _ (by omega)]
  rw [show 288*(n+p)=96*(3*n+3*p) by omega]
  exact Toggle.periodic (by omega : 0<3*p) k

end Rule30.LampStop.Borrow.Toggle.Probe
