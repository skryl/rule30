import Rule30.LampStopBorrowToggleWriteAlarm

/-!
Commands can apply any unary Boolean map or test the live bit. The
compiler handles a command independently of its incoming bit. A
test toggles twice and restores the original value. No other
command can produce a READ report.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write

def unary (g : Bool → Bool) : Cmd := ⟨g false == g true,g false⟩

theorem all_maps (g : Bool → Bool) (s : Bool) :
    (unary g).apply s=g s := by
  cases s <;> unfold unary Cmd.apply <;> cases g false <;> cases g true <;> rfl

inductive Op where
  | change (c : Cmd)
  | read
  deriving DecidableEq, Repr

def Op.apply (o : Op) (s : Bool) := match o with
  | .change c => c.apply s
  | .read => s

abbrev Script := Nat → Op

def idle : Cmd := ⟨false,false⟩
def flip : Cmd := ⟨false,true⟩

def first : Op → Cmd
  | .change _ => idle
  | .read => flip

def second : Op → Cmd
  | .change c => c
  | .read => flip

def compile (g : Script) : Input := fun k =>
  if k%3=0 then first (g (k/3)) else if k%3=1 then second (g (k/3)) else idle

def state (g : Script) (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => (g n).apply (state g s n)

theorem chunk (g : Script) (n : Nat) :
    compile g (3*n)=first (g n) ∧ compile g (3*n+1)=second (g n) ∧
    compile g (3*n+2)=idle := by
  simp only [compile,show 3*n%3=0 by omega,show (3*n+1)%3=1 by omega,
    show (3*n+2)%3=2 by omega,show 3*n/3=n by omega,
    show (3*n+1)/3=n by omega,show (3*n+2)/3=n by omega]
  simp

theorem adjacent (g : Script) (k : Nat) :
    compile g k=flip ∧ (compile g (k+1)).launch=true ↔ ∃n,k=3*n ∧ g n=.read := by
  constructor
  · rintro ⟨p,q⟩
    let n := k/3
    have e : k=3*n ∨ k=3*n+1 ∨ k=3*n+2 := by unfold n;omega
    obtain ⟨a,_,b⟩ := chunk g n
    rcases e with z|z|z
    · rw [z,a] at p
      refine ⟨n,z,?_⟩
      cases h : g n
      · rw [h] at p
        simp [first,idle,flip] at p
      rfl
    · rw [z,show 3*n+1+1=3*n+2 by omega,b] at q
      contradiction
    rw [z,b] at p
    contradiction
  rintro ⟨n,rfl,x⟩
  obtain ⟨a,b,_⟩ := chunk g n
  rw [a,b,x];exact ⟨rfl,rfl⟩

theorem computes (g : Script) (s : Bool) (n : Nat) :
    value (compile g) s (3*n)=state g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,c⟩ := chunk g n
    rw [show 3*(n+1)=3*n+2+1 by omega,value,c,value,b,value,a,ih,state]
    cases g n with
    | read => cases state g s n <;> rfl
    | change d => cases state g s n <;> rcases d with ⟨_|_,_|_⟩ <;> rfl

variable {g : Script} {x : Row} {s : Bool}

theorem raw (h : Fits x (load (compile g) s)) (n : Nat) :
    run x (288*n) (-19)=state g s n := by
  rw [show 288*n=96*(3*n) by omega,register h,computes]

theorem exact_time (h : Fits x (load (compile g) s)) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃n,t=288*n+96 ∧ g n=.read ∧ state g s n=true := by
  rw [match_time h]
  constructor
  · rintro ⟨k,q,a,b⟩
    obtain ⟨n,rfl,r⟩ := (adjacent g k).mp b
    exact ⟨n,by omega,r,by rwa [←computes]⟩
  rintro ⟨n,q,u,v⟩
  exact ⟨3*n,by omega,by rwa [computes],(adjacent _ _).mpr ⟨n,rfl,u⟩⟩

theorem reuses (h : Fits x (load (compile g) s)) (n : Nat) :
    run x (288*(n+1)) (-19)=(g n).apply (run x (288*n) (-19)) := by
  rw [raw h,raw h,state]

end Rule30.LampStop.Borrow.Toggle.Write
