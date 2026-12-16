import Rule30.DoubleRelayLamp

/-! Ordinary five-state maps realize the three symbols of a command.
The same western program serves all starting labels. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def code (a : Mealy.Instruction) (q : State) := labelAt (Badge.mask a.emit) q
def last (a : Mealy.Instruction) (q : State) := mark (Badge.mask a.emit) (code a q)
def finish (a b : Mealy.Instruction) (y : State) :=
  code b (a.move (code a (recover (Badge.mask a.emit) y)))

def data (p : Mealy.Program) (s : Nat → State) (j : Nat) :=
  (if j%3=2 then last else code) (p (j/3)) (s (j/3))
def command (p : Mealy.Program) (j : Nat) : State → State :=
  if j%3=0 then id else if j%3=1 then mark (Badge.mask (p (j/3)).emit)
  else finish (p (j/3)) (p (j/3+1))

def input (p : Mealy.Program) (q : State) := Flow.install (command p) (code (p 0) q)

variable {p : Mealy.Program} {s : Nat → State}

theorem vacant (p : Mealy.Program) (s : Nat → State) (j : Nat) :
    data p s j=0 ↔ s (j/3)=0 := by
  unfold data
  split
  · exact (correct _ _).last
  exact (correct _ _).first

theorem triple (p : Mealy.Program) (s : Nat → State) (i : Nat) :
    data p s (3*i)=code (p i) (s i) ∧ data p s (3*i+1)=code (p i) (s i) ∧
    data p s (3*i+2)=last (p i) (s i) := by
  simp only [data,show 3*i%3=0 by omega,show (3*i+1)%3=1 by omega,show (3*i+2)%3=2 by omega,
    show 3*i/3=i by omega,show (3*i+1)/3=i by omega,show (3*i+2)/3=i by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem next (h : Badge.Execution p s) (j : Nat) :
    command p j (data p s j)=data p s (j+1) := by
  let i := j/3
  obtain ⟨a,b,c⟩ := triple p s i
  have q : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by unfold i;omega
  unfold command
  rcases q with q|q|q
  · rw [if_pos (by omega),q,a,b];rfl
  · rw [if_neg (by omega),if_pos (by omega)]
    change mark (Badge.mask (p i).emit) _=_
    rw [q,b,c];rfl
  rw [if_neg (by omega),if_neg (by omega)]
  change finish (p i) (p (i+1)) _=_
  rw [show j+1=3*(i+1) by omega,(triple p s (i+1)).1,q,c]
  have r : code (p i) (recover (Badge.mask (p i).emit) (last (p i) (s i)))=s i :=
    (correct _ _).restore
  rw [finish,r,h]

theorem path (h : Badge.Execution p s) :
    Flow.Path (command p) 0 (run (input p (s 0)) 663) (data p s) := by
  apply Flow.Gate.path
  · exact Flow.start _ _
  intro n;rw [Nat.zero_add,next h]

theorem expanded {n r : Nat} (h : Mealy.Repeats p n r) :
    Stream.Repeats (Flow.board (command p)) (3*n+1) (3*r) := by
  refine ⟨Nat.mul_pos (by decide) h.1,?_⟩
  rintro (_|i) l
  · omega
  rw [show i+1+3*r=i+3*r+1 by omega]
  simp only [Flow.board,command,show (i+3*r)/3=i/3+r by omega,
    show (i+3*r)%3=i%3 by omega,h.2 _ (by omega : n≤i/3),
    show i/3+r+1=i/3+1+r by omega,h.2 _ (by omega : n≤i/3+1)]

def compile (p : Mealy.Program) (n r : Nat) (g : Word → State) :=
  Stream.compile (Flow.board (command p)) (3*n+1) (3*r) (code (p 0) ∘ g)

theorem encoded {n r : Nat} (h : Mealy.Repeats p n r) (g : Word → State) (w : Word) :
    (compile p n r g).row w=input p (g w) := (expanded h).built _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
