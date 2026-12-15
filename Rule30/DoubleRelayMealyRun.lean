import Rule30.DoubleRelayMealyFrame

/-! A sequence of arbitrary four-state binary-output operations on one
physical station. Only the program enters the command tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def command (p : Program) (j : Nat) : State → State :=
  let g := p (j/3)
  if j%3=0 then id else if j%3=1 then stamp g.emit else g.move ∘ recover (stamp g.emit)

def input (p : Program) (x : State) := Flow.install (command p) x

structure Execution (p : Program) (s : Nat → State) : Prop where
  alive : ∀ i,s i≠0
  step : ∀ i,(p i).move (s i)=s (i+1)

variable {p : Program} {s : Nat → State}

theorem Execution.next (h : Execution p s) (j : Nat) :
    command p j (data p s j)=data p s (j+1) := by
  let i := j/3
  obtain ⟨c,g,z⟩ := triple p s i
  have q : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by unfold i;omega
  dsimp only [command]
  rcases q with q|q|q
  · rw [if_pos (by omega),q,c,g];rfl
  · rw [if_neg (by omega),if_pos (by omega)]
    change stamp (p i).emit _=_
    rw [q,g,z]
  rw [if_neg (by omega),if_neg (by omega)]
  change (p i).move (recover (stamp (p i).emit) _)=_
  rw [show j+1=3*(i+1) by omega,(triple p s (i+1)).1,q,z,
    (correct _ _ (h.alive i)).2.1,h.step]

theorem Execution.path (h : Execution p s) :
    Flow.Path (command p) 0 (run (input p (s 0)) 663) (data p s) := by
  apply Flow.Gate.path
  · exact Flow.start _ _
  intro n;rw [Nat.zero_add,h.next]

theorem Execution.written (h : Execution p s) (i : Nat) :
    Flow.Gate (command p) (3*i) (run (input p (s 0)) (Serial.writeTime (3*i))) (s i) := by
  have v := h.path.received (3*i)
  rw [(triple p s i).1] at v
  exact v

theorem Execution.decoded (h : Execution p s) (x : State) (b : Bool) (t : Nat) :
    frame x b (FiveRead.read (run (input p (s 0)))) t ↔
      ∃ i,t=date i ∧ s i=x ∧ (p i).emit (s i)=b :=
  Mealy.decoded (FiveRead.track h.path).view h.alive x b t

theorem Execution.events (h : Execution p s) (b : Bool) (t : Nat) :
    report b (FiveRead.read (run (input p (s 0)))) t ↔
      ∃ i,t=date i ∧ (p i).emit (s i)=b :=
  Mealy.events (FiveRead.track h.path).view h.alive b t

theorem exterior (p : Program) (x y : State) (j : Int) (l : j< -2 ∨ 31<j) :
    input p x j=input p y j :=
  Stream.exterior _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

def Repeats (p : Program) (n r : Nat) := 0<r ∧ ∀ i,n≤i → p (i+r)=p i

theorem Repeats.expanded {n r : Nat} (h : Repeats p n r) :
    Stream.Repeats (Flow.board (command p)) (3*n+1) (3*r) := by
  refine ⟨Nat.mul_pos (by decide) h.1,?_⟩
  rintro (_|i) l
  · omega
  rw [show i+1+3*r=i+3*r+1 by omega]
  simp only [Flow.board,command,show (i+3*r)/3=i/3+r by omega,
    show (i+3*r)%3=i%3 by omega,h.2 _ (by omega : n≤i/3)]

def compile (p : Program) (n r : Nat) :=
  Stream.compile (Flow.board (command p)) (3*n+1) (3*r)

theorem Repeats.encoded {n r : Nat} (h : Repeats p n r) (g : Word → State) (w : Word) :
    (compile p n r g).row w=input p (g w) := h.expanded.built g w

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
