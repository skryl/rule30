import Rule30.DoubleRelayBadge

/-! A three-packet realization of all five states. The initial register
and both command phases are computed from the program alone apart from
the supplied input. A stop can be encoded by the ordinary transition to zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def code (p : Mealy.Program) (i : Nat) (q : State) := labelAt (mask (p i).emit) q
def third (p : Mealy.Program) (i : Nat) (q : State) := mark (mask (p i).emit) (code p i q)
def data (p : Mealy.Program) (s : Nat → State) (j : Nat) :=
  let i := j/3
  if j%3=2 then third p i (s i) else code p i (s i)

def finish (a b : Mealy.Instruction) (y : State) :=
  let m := mask a.emit
  labelAt (mask b.emit) (a.move (labelAt m (recover m y)))

def command (p : Mealy.Program) (j : Nat) : State → State :=
  let i := j/3
  if j%3=0 then id else if j%3=1 then mark (mask (p i).emit)
  else finish (p i) (p (i+1))

def input (p : Mealy.Program) (q : State) := Flow.install (command p) (code p 0 q)
def Execution (p : Mealy.Program) (s : Nat → State) := ∀ i,(p i).move (s i)=s (i+1)

variable {p : Mealy.Program} {s : Nat → State}

theorem triple (p : Mealy.Program) (s : Nat → State) (i : Nat) :
    data p s (3*i)=code p i (s i) ∧ data p s (3*i+1)=code p i (s i) ∧
    data p s (3*i+2)=third p i (s i) := by
  simp only [data,show 3*i%3=0 by omega,show (3*i+1)%3=1 by omega,show (3*i+2)%3=2 by omega,
    show 3*i/3=i by omega,show (3*i+1)/3=i by omega,show (3*i+2)/3=i by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem Execution.next (h : Execution p s) (j : Nat) :
    command p j (data p s j)=data p s (j+1) := by
  let i := j/3
  obtain ⟨a,b,c⟩ := triple p s i
  have q : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by unfold i;omega
  dsimp only [command]
  rcases q with q|q|q
  · rw [if_pos (by omega),q,a,b];rfl
  · rw [if_neg (by omega),if_pos (by omega)]
    change mark (mask (p i).emit) _=_
    rw [q,b,c];rfl
  rw [if_neg (by omega),if_neg (by omega)]
  change finish (p i) (p (i+1)) _=_
  rw [show j+1=3*(i+1) by omega,(triple p s (i+1)).1,q,c]
  dsimp only [finish,third,code]
  rw [(correct _ _).2.1,h]

theorem Execution.path (h : Execution p s) :
    Flow.Path (command p) 0 (run (input p (s 0)) 663) (data p s) := by
  apply Flow.Gate.path
  · exact Flow.start _ _
  intro n;rw [Nat.zero_add,h.next]

theorem Execution.written (h : Execution p s) (i : Nat) :
    Flow.Gate (command p) (3*i) (run (input p (s 0)) (Serial.writeTime (3*i))) (code p i (s i)) := by
  have v := h.path.received (3*i)
  rw [(triple p s i).1] at v
  exact v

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
  Stream.compile (Flow.board (command p)) (3*n+1) (3*r) (code p 0 ∘ g)

theorem encoded {n r : Nat} (h : Mealy.Repeats p n r) (g : Word → State) (w : Word) :
    (compile p n r g).row w=input p (g w) := (expanded h).built _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
