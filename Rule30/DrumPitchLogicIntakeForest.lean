import Rule30.DrumPitchLogicIntakeTreeLiteral
import Rule30.DrumPitchLogicIntakeRelayAffine

/-! Two independent bits and their parity each seed a ternary tree.
In increasing order of live slots, the three children of node n
have indices 3+3n, 4+3n, 5+3n. A hold changes only the rear phase.
Two holds cancel, so the final child can repeat the action of its
parent. The three roots each use the three-cycle rotation. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def exchange : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | n+3 => (n%3==2) && exchange (n/3)
termination_by n => n
decreasing_by omega

theorem rule (n : Nat) : exchange (n+3)=((n%3==2) && exchange (n/3)) := by rw [exchange]

theorem leading : exchange 0=true ∧ exchange 1=true ∧ exchange 2=true := by simp [exchange]

def advance (rotate : Bool) (u : Data) :=
  if rotate then Relay.rotate u else Delay.advance true u

def reverse (rotate : Bool) (u : Data) :=
  if rotate then Relay.rotate (Relay.rotate u) else Delay.advance true u

theorem actions : ∀r u,
    advance r (reverse r u)=u ∧ rear (advance r u)=xor (rear u) (front u) ∧
    (if r then Relay.hidden (advance r u) else advance r u)=Delay.advance true u := by decide

theorem twice : ∀u,advance false (advance false u)=u := by decide

def value (u : Data) : Nat → Data
  | 0 => u
  | n+1 => advance (exchange n) (value u n)

def unwind : Nat → Data → Data
  | 0,u => u
  | n+1,u => unwind n (reverse (exchange n) u)

theorem restored (n : Nat) (u : Data) : value (unwind n u) n=u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [value,unwind,ih,(actions _ _).1]

def child (n : Nat) (t : Fin 3) := 3*n+3+t.val

theorem pattern (n : Nat) :
    exchange (3*n+3)=false ∧ exchange (3*n+3+1)=false ∧
    exchange (3*n+3+2)=exchange n := by
  rw [show 3*n+3+1=3*n+1+3 by omega,show 3*n+3+2=3*n+2+3 by omega]
  rw [rule (3*n),rule (3*n+1),rule (3*n+2),show 3*n%3=0 by omega,show (3*n+1)%3=1 by omega,
    show (3*n+2)%3=2 by omega,show (3*n+2)/3=n by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem firstChild (u : Data) (n : Nat) : value u (3*n+3)=value u n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,value,value,value,value,leading.2.2,leading.2.1,leading.1]
    exact Relay.cycle u
  | succ n ih =>
    obtain ⟨x,y,z⟩ := pattern n
    rw [show 3*(n+1)+3=3*n+3+2+1 by omega,value,z,value,y,value,x,twice,ih]
    rfl

theorem children (u : Data) (n : Nat) (t : Fin 3) :
    value u (child n t)=(if t=1 then advance false (value u n) else value u n) := by
  obtain ⟨x,y,_⟩ := pattern n
  rcases (by decide : ∀t : Fin 3,t=0 ∨ t=1 ∨ t=2) t with e|e|e
  · subst t;exact firstChild u n
  · subst t
    change value u (3*n+3+1)=advance false (value u n)
    rw [value,x,firstChild]
  subst t
  change value u (3*n+3+2)=value u n
  rw [value,y,value,x,twice,firstChild]

theorem inherits (u : Data) (n : Nat) (t : Fin 3) :
    front (value u (child n t))=front (value u n) := by
  rw [children]
  split
  · exact (Delay.values true _).1
  rfl

def root (a c : Bool) (r : Fin 3) := if r=0 then c else if r=1 then a else xor a c

theorem roots (a c : Bool) (r : Fin 3) : front (value (mk c a) r.val)=root a c r := by
  rcases (by decide : ∀t : Fin 3,t=0 ∨ t=1 ∨ t=2) r with h|h|h
  · subst r;exact (by decide : ∀x y,front (mk y x)=y) a c
  · subst r
    change front (value (mk c a) 1)=a
    rw [value,leading.1]
    exact (by decide : ∀x y,front (advance true (mk y x))=x) a c
  subst r
  change front (value (mk c a) 2)=xor a c
  rw [value,value,leading.2.1,leading.1]
  exact (by decide : ∀x y,front (advance true (advance true (mk y x)))=xor x y) a c

def node (r : Fin 3) : Nat → Nat → Nat
  | 0,_ => r.val
  | n+1,i => child (node r n (i/3)) ⟨i%3,by omega⟩

theorem copies (a c : Bool) (r : Fin 3) (n i : Nat) :
    front (value (mk c a) (node r n i))=root a c r := by
  induction n generalizing i with
  | zero => exact roots a c r
  | succ n ih => rw [node,inherits,ih]

theorem distinct (n : Nat) {r s : Fin 3} {i j : Nat} (a : i<3^n) (b : j<3^n)
    (h : node r n i=node s n j) : r=s ∧ i=j := by
  induction n generalizing i j with
  | zero =>
    rw [Nat.pow_zero] at a b
    exact ⟨Fin.ext h,by omega⟩
  | succ n ih =>
    rw [node,node,child,child] at h
    dsimp only at h
    rw [Nat.pow_succ] at a b
    have l : node r n (i/3)=node s n (j/3) := by omega
    obtain ⟨e,t⟩ := ih (i:=i/3) (j:=j/3) (by omega) (by omega) l
    exact ⟨e,by omega⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
